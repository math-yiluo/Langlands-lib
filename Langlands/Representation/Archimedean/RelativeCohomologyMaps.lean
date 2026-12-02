import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.LinearAlgebra.OperatorIntertwinerScalarExtension

/-! # Coefficient maps on relative cohomology of a Harish-Chandra pair -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W X : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

variable (P : HarishChandraPair K L)
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}
  {ρX : Representation ℂ K X} {πX : L →ₗ⁅ℂ⁆ Module.End ℂ X}

/-- The space of linear maps intertwining both the group and the Lie algebra actions. -/
abbrev coefficientIntertwiners (ρV : Representation ℂ K V) (πV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρW : Representation ℂ K W) (πW : L →ₗ⁅ℂ⁆ Module.End ℂ W) :=
  operatorIntertwiners (Sum.elim (fun k => ρV k) (fun x => πV x))
    (Sum.elim (fun k => ρW k) (fun x => πW x))

theorem mem_coefficientIntertwiners {f : V →ₗ[ℂ] W} :
    f ∈ coefficientIntertwiners ρV πV ρW πW ↔
      (∀ k v, f (ρV k v) = ρW k (f v)) ∧ (∀ x v, f (πV x v) = πW x (f v)) := by
  constructor
  · intro h
    exact ⟨fun k v => h (Sum.inl k) v, fun x v => h (Sum.inr x) v⟩
  · rintro ⟨hK, hL⟩ (k | x) v
    · exact hK k v
    · exact hL x v

variable (f : coefficientIntertwiners ρV πV ρW πW)

private theorem differential_compAlternatingMap (q : ℕ) (z : L [⋀^Fin q]→ₗ[ℂ] V)
    (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential πW q (f.1.compAlternatingMap z) x =
      f.1 (chevalleyEilenbergDifferential πV q z x) := by
  simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply,
    map_add, map_sum, map_zsmul, (mem_coefficientIntertwiners.mp f.2).2]

private theorem compAlternatingMap_mem_cochains (q : ℕ) {z : L [⋀^Fin q]→ₗ[ℂ] V}
    (hz : z ∈ P.cochains ρV πV q) : f.1.compAlternatingMap z ∈ P.cochains ρW πW q := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    simp only [LinearMap.compAlternatingMap_apply, hz.1.1 x i hi, map_zero]
  · intro y hy x
    change πW y (f.1 (z x)) = ∑ i, f.1 (z (Function.update x i ⁅y, x i⁆))
    rw [← hL, hz.1.2 y hy, map_sum]
  · intro k x
    change f.1 (z (fun i => P.ad k (x i))) = ρW k (f.1 (z x))
    rw [hz.2 k x, hK]

private def cocyclesMap (q : ℕ) : P.cocycles ρV πV q →ₗ[ℂ] P.cocycles ρW πW q :=
  ((f.1.compAlternatingMapₗ ℂ).comp (P.cocycles ρV πV q).subtype).codRestrict _ (by
    intro z
    refine ⟨compAlternatingMap_mem_cochains P f q z.2.1, ?_⟩
    change chevalleyEilenbergDifferential πW q (f.1.compAlternatingMap z.1) = 0
    funext x
    rw [differential_compAlternatingMap f, LinearMap.mem_ker.mp z.2.2]
    exact f.1.map_zero)

private theorem cocyclesMap_mem_coboundaries (q : ℕ) {z : P.cocycles ρV πV q}
    (hz : z ∈ P.coboundaries ρV πV q) :
    cocyclesMap P f q z ∈ P.coboundaries ρW πW q := by
  cases q with
  | zero =>
    change z ∈ (⊥ : Submodule ℂ (P.cocycles ρV πV 0)) at hz
    change cocyclesMap P f 0 z ∈ (⊥ : Submodule ℂ (P.cocycles ρW πW 0))
    rw [Submodule.mem_bot] at hz
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨w, hw, hdiff⟩ := hz
    refine ⟨f.1.compAlternatingMap w, compAlternatingMap_mem_cochains P f q hw, ?_⟩
    funext x
    rw [differential_compAlternatingMap f, congrFun hdiff x]
    rfl

/-- The map on relative cohomology obtained by postcomposing cochains with a coefficient map. -/
def cohomologyMap (q : ℕ) : P.cohomology ρV πV q →ₗ[ℂ] P.cohomology ρW πW q :=
  (P.coboundaries ρV πV q).mapQ (P.coboundaries ρW πW q) (cocyclesMap P f q)
    (fun _ hz => cocyclesMap_mem_coboundaries P f q hz)

/-- Composition of coefficient intertwiners. -/
def coefficientIntertwinersComp (g : coefficientIntertwiners ρW πW ρX πX) :
    coefficientIntertwiners ρV πV ρX πX :=
  ⟨g.1.comp f.1, mem_coefficientIntertwiners.mpr
    ⟨fun k v => by simp only [LinearMap.comp_apply, (mem_coefficientIntertwiners.mp f.2).1,
        (mem_coefficientIntertwiners.mp g.2).1],
      fun x v => by simp only [LinearMap.comp_apply, (mem_coefficientIntertwiners.mp f.2).2,
        (mem_coefficientIntertwiners.mp g.2).2]⟩⟩

/-- The identity coefficient intertwiner. -/
def coefficientIntertwinersId (ρV : Representation ℂ K V) (πV : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    coefficientIntertwiners ρV πV ρV πV :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

@[simp] theorem cohomologyMap_id (q : ℕ) :
    P.cohomologyMap (coefficientIntertwinersId ρV πV) q = LinearMap.id := by
  apply LinearMap.ext
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

theorem cohomologyMap_comp (g : coefficientIntertwiners ρW πW ρX πX) (q : ℕ) :
    P.cohomologyMap (coefficientIntertwinersComp f g) q =
      (P.cohomologyMap g q).comp (P.cohomologyMap f q) := by
  apply LinearMap.ext
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- A split injection of coefficients induces an injection on relative cohomology. -/
theorem cohomologyMap_injective_of_retraction (g : coefficientIntertwiners ρW πW ρV πV)
    (hg : g.1.comp f.1 = LinearMap.id) (q : ℕ) :
    Function.Injective (P.cohomologyMap f q) := by
  have h : coefficientIntertwinersComp f g = coefficientIntertwinersId ρV πV :=
    Subtype.ext hg
  have he := P.cohomologyMap_comp f g q
  rw [h, cohomologyMap_id] at he
  exact Function.LeftInverse.injective (fun c => (LinearMap.congr_fun he c).symm)

/-- The map on cohomology is linear in the coefficient intertwiner. -/
def cohomologyMapLinear (q : ℕ) : coefficientIntertwiners ρV πV ρW πW →ₗ[ℂ]
    (P.cohomology ρV πV q →ₗ[ℂ] P.cohomology ρW πW q) where
  toFun f := P.cohomologyMap f q
  map_add' f g := by
    apply LinearMap.ext
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change (P.coboundaries ρW πW q).mkQ (cocyclesMap P (f + g) q z) =
      (P.coboundaries ρW πW q).mkQ (cocyclesMap P f q z) +
        (P.coboundaries ρW πW q).mkQ (cocyclesMap P g q z)
    rw [← map_add]
    exact congrArg (P.coboundaries ρW πW q).mkQ (Subtype.ext rfl)
  map_smul' a f := by
    apply LinearMap.ext
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change (P.coboundaries ρW πW q).mkQ (cocyclesMap P (a • f) q z) =
      a • (P.coboundaries ρW πW q).mkQ (cocyclesMap P f q z)
    rw [← map_smul]
    exact congrArg (P.coboundaries ρW πW q).mkQ (Subtype.ext rfl)

end Langlands.Archimedean.HarishChandraPair
