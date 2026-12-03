import Langlands.Representation.Archimedean.HarishChandraPair

/-! # Pullback on relative cohomology -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' L L' V : Type*} [Group K] [Group K'] [LieRing L] [LieAlgebra ℂ L]
  [LieRing L'] [LieAlgebra ℂ L'] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K L} {P' : HarishChandraPair K' L'}
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρ' : Representation ℂ K' V} {π' : L' →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Group and Lie algebra maps that preserve the subalgebra and the adjoint
action, and identify the coefficient actions by pullback. -/
structure CohomologyPullback (P : HarishChandraPair K L) (P' : HarishChandraPair K' L')
    (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρ' : Representation ℂ K' V) (π' : L' →ₗ⁅ℂ⁆ Module.End ℂ V) where
  groupHom : K →* K'
  lieHom : L →ₗ⁅ℂ⁆ L'
  map_mem : ∀ x ∈ P.kAlgebra, lieHom x ∈ P'.kAlgebra
  map_ad : ∀ k x, lieHom (P.ad k x) = P'.ad (groupHom k) (lieHom x)
  group_action : ∀ k, ρ' (groupHom k) = ρ k
  lie_action : ∀ x, π' (lieHom x) = π x

namespace CohomologyPullback

variable (f : CohomologyPullback P P' ρ π ρ' π')

private theorem comp_update {q : ℕ} (a : L →ₗ[ℂ] L') (x : Fin q → L) (i : Fin q) (y : L) :
    (fun j => a (Function.update x i y j)) =
      Function.update (fun j => a (x j)) i (a y) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

private theorem compLinearMap_mem_cochains (q : ℕ) {z : L' [⋀^Fin q]→ₗ[ℂ] V}
    (hz : z ∈ P'.cochains ρ' π' q) :
    z.compLinearMap f.lieHom.toLinearMap ∈ P.cochains ρ π q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    exact hz.1.1 (fun j => f.lieHom (x j)) i (f.map_mem (x i) hi)
  · intro y hy x
    change π y (z (fun i => f.lieHom (x i))) =
      ∑ i, z (fun j => f.lieHom (Function.update x i ⁅y, x i⁆ j))
    rw [← f.lie_action y, hz.1.2 (f.lieHom y) (f.map_mem y hy)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun j => f.lieHom (Function.update x i ⁅y, x i⁆ j)) =
        Function.update (fun j => f.lieHom (x j)) i (f.lieHom ⁅y, x i⁆) from
      comp_update f.lieHom.toLinearMap x i ⁅y, x i⁆, f.lieHom.map_lie]
  · intro k x
    change z (fun i => f.lieHom (P.ad k (x i))) = ρ k (z (fun i => f.lieHom (x i)))
    simp_rw [f.map_ad]
    rw [hz.2 (f.groupHom k), f.group_action]

private theorem differential_compLinearMap (q : ℕ) (z : L' [⋀^Fin q]→ₗ[ℂ] V)
    (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (z.compLinearMap f.lieHom.toLinearMap) x =
      chevalleyEilenbergDifferential π' q z (fun i => f.lieHom (x i)) := by
  simp only [chevalleyEilenbergDifferential_apply, AlternatingMap.compLinearMap_apply,
    LieHom.coe_toLinearMap]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [f.lie_action] <;> rfl
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h := comp_update f.lieHom.toLinearMap (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆
    change (fun a => f.lieHom (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆ a)) =
      Function.update (fun a => f.lieHom (Fin.removeNth j x a)) i
        (f.lieHom ⁅x i.castSucc, x j⁆) at h
    rw [h, f.lieHom.map_lie] <;> rfl

private def cocyclesMap (q : ℕ) : P'.cocycles ρ' π' q →ₗ[ℂ] P.cocycles ρ π q where
  toFun z := ⟨z.val.compLinearMap f.lieHom.toLinearMap, by
    refine ⟨f.compLinearMap_mem_cochains q z.property.1, ?_⟩
    apply LinearMap.mem_ker.mpr
    funext x
    rw [f.differential_compLinearMap, LinearMap.mem_ker.mp z.property.2] <;> rfl⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (AlternatingMap.ext fun _ => rfl)

private theorem cocyclesMap_mem_coboundaries (q : ℕ) {z : P'.cocycles ρ' π' q}
    (hz : z ∈ P'.coboundaries ρ' π' q) : f.cocyclesMap q z ∈ P.coboundaries ρ π q := by
  cases q with
  | zero =>
    change z ∈ (⊥ : Submodule ℂ (P'.cocycles ρ' π' 0)) at hz
    change f.cocyclesMap 0 z ∈ (⊥ : Submodule ℂ (P.cocycles ρ π 0))
    rw [Submodule.mem_bot] at hz
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨w, hw, hdiff⟩ := hz
    refine ⟨w.compLinearMap f.lieHom.toLinearMap, f.compLinearMap_mem_cochains q hw, ?_⟩
    funext x
    rw [f.differential_compLinearMap, congrFun hdiff (fun i => f.lieHom (x i))] <;> rfl

/-- Pull back a relative cohomology class by precomposing its cochains with the Lie map. -/
def cohomologyMap (q : ℕ) : P'.cohomology ρ' π' q →ₗ[ℂ] P.cohomology ρ π q :=
  (P'.coboundaries ρ' π' q).mapQ (P.coboundaries ρ π q) (f.cocyclesMap q)
    (fun _ hz => f.cocyclesMap_mem_coboundaries q hz)

/-- If the pullback admits a section on Lie algebras with compatible actions,
it is injective on cohomology. -/
theorem cohomologyMap_injective_of_section (g : CohomologyPullback P' P ρ' π' ρ π)
    (h : Function.LeftInverse f.lieHom g.lieHom) (q : ℕ) :
    Function.Injective (f.cohomologyMap q) := by
  have hr : Function.LeftInverse (g.cohomologyMap q) (f.cohomologyMap q) := by
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change (P'.coboundaries ρ' π' q).mkQ (g.cocyclesMap q (f.cocyclesMap q z)) =
      (P'.coboundaries ρ' π' q).mkQ z
    congr 1
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change z.val (fun i => f.lieHom (g.lieHom (x i))) = z.val x
    rw [show (fun i => f.lieHom (g.lieHom (x i))) = x from funext fun i => h (x i)]
  exact hr.injective

end CohomologyPullback

end Langlands.Archimedean.HarishChandraPair
