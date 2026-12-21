import Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients

/-! # The unramified factor when the two sets of places agree -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {S : Finset (Place F)} {T : GeometricTests ζ S}

namespace UnramifiedProduct

omit [NumberField F] in
private theorem noPlaces (S : Finset (Place F)) : IsEmpty ↥(S \ S) := by
  rw [Finset.sdiff_self]
  infer_instance

/-- The only point of the empty product. -/
def emptyPoint (G : GlobalKGroup F) (S : Finset (Place F)) : G.Points (S \ S) :=
  let _ := noPlaces S
  ⟨fun w => isEmptyElim w, 1⟩

theorem emptyPoint_unique (x : G.Points (S \ S)) : x = emptyPoint G S := by
  let _ := noPlaces S
  obtain ⟨j, x⟩ := x
  have hj : j = (emptyPoint G S).1 := Subsingleton.elim _ _
  subst j
  exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)

/-- The single bounded class over the empty set of places. -/
def emptyClass (Z : GlobalCentralTorus G) (S : Finset (Place F)) : Z.unramifiedClasses S S := by
  let j := (emptyPoint G S).1
  let x : G.ComponentPoints (S \ S) j := 1
  refine ⟨Z.orbit (fun _ => ⊤) j x, ⟨j, ⟨x, trivial⟩, rfl⟩, ⟨j, x⟩, ?_, ?_⟩
  · exact ⟨1, 1, by simp⟩
  · let _ := G.componentPointTopology (S \ S) j
    exact ⟨{1}, isCompact_singleton, fun n => ⟨1, by simp [x]⟩⟩

theorem mem_empty_class (k : Z.unramifiedClasses S S) (x : G.Points (S \ S)) :
    x ∈ k.val := by
  obtain ⟨y, hy, _⟩ := k.property.2
  rw [(emptyPoint_unique x).trans (emptyPoint_unique y).symm]
  exact hy

theorem emptyClass_unique (k : Z.unramifiedClasses S S) : k = emptyClass Z S := by
  ext x
  exact iff_of_true (mem_empty_class k x) (mem_empty_class _ x)

private theorem empty_character (z : Z.Points (S \ S)) : ζ.onPlaces (S \ S) z = 1 := by
  let _ := noPlaces S
  rw [show z = 1 from Subsingleton.elim _ _, map_one]

variable (D : DistributionBasis ζ S T)

/-- For `V = S`, the tensor product is scalar multiplication and the
orbital integral is evaluation at the single point with mass one. -/
def empty : UnramifiedProduct D D where
  subset := Finset.Subset.refl S
  stabilizer _ _ _ z _ := empty_character z
  tests := ⊤
  equivariant g j y z := by
    rw [empty_character, Units.val_one, inv_one, one_mul]
    apply congrArg g.val
    exact (emptyPoint_unique (S := S) (G := G) _).trans (emptyPoint_unique _).symm
  tensor := LinearMap.mk₂ ℂ
    (fun (f : T.space) (g : ↥(⊤ : Submodule ℂ (G.Points (S \ S) → ℂ))) =>
      g.val (emptyPoint G S) • f)
    (by intros; rw [smul_add]) (by intros; rw [smul_comm])
    (by intros; exact add_smul _ _ _) (by intros; exact mul_smul _ _ _)
  tensor_apply f g p := by
    split
    · rw [emptyPoint_unique (S := S) (G.restrictPoints (V := S \ S)
          Finset.sdiff_subset (GeometricTests.forgetHeight Z S p))]
      exact mul_comm (g.val (emptyPoint G S)) (f.val p)
    · next hp => exact (hp p.2.property).elim
  orbital _ := (LinearMap.proj (emptyPoint G S)).comp (Submodule.subtype ⊤)
  orbital_support k g h := h _ (mem_empty_class k _)
  pair e _ := Finsupp.single e 1
  pair_apply e k f g := by
    rw [Finsupp.sum_single_index (by simp), one_mul]
    change D.invariant e (g.val (emptyPoint G S) • f) = _ * g.val (emptyPoint G S)
    rw [map_smul, smul_eq_mul, mul_comm]
  productClass c _ := c
  productClass_mem _ _ _ h _ := h
  pair_orbital _ _ := rfl

/-- The unramified unit over no places is the constant one function. -/
def emptyUnit : (empty D).tests := ⟨1, Submodule.mem_top⟩

/-- Both product maps forget the empty factor. Its unique extended
endoscopic class is stable, with transfer coefficient one. -/
def emptyIndexed : (empty D).Indexed where
  product e _ := e
  pair_eq _ _ := rfl
  product_injective := fun x y h => Prod.ext h
    ((emptyClass_unique x.2).trans (emptyClass_unique y.2).symm)
  Stable := Z.unramifiedClasses S S
  stableClasses := Set.univ
  stableOrbital := (empty D).orbital
  transferRow k := Finsupp.single k 1
  transfer_law k g := by rw [Finsupp.sum_single_index (by simp), one_mul]
  productE d _ := d
  productE_apply d l f g := by
    change D.endoscopic d (g.val (emptyPoint G S) • f) = _ * g.val (emptyPoint G S)
    rw [map_smul, smul_eq_mul, mul_comm]
  productE_injective := fun x y h => Prod.ext h
    ((emptyClass_unique x.2).trans (emptyClass_unique y.2).symm)

@[simp] theorem emptyIndexed_product (e : D.Γ) (k : Z.unramifiedClasses S S) :
    (emptyIndexed D).product e k = e := rfl

@[simp] theorem emptyIndexed_productE (d : D.ΔE) (l : (emptyIndexed D).Stable) :
    (emptyIndexed D).productE d l = d := rfl

@[simp] theorem unramifiedOrbital_emptyUnit (k : Z.unramifiedClasses S S) :
    (empty D).unramifiedOrbital (emptyUnit D) k = 1 := rfl

@[simp] theorem stableUnramifiedOrbital_emptyUnit (l : (emptyIndexed D).Stable) :
    (emptyIndexed D).stableUnramifiedOrbital (emptyUnit D) l = 1 := rfl

private theorem emptyClass_set {s : Set (Z.unramifiedClasses S S)}
    (h : emptyClass Z S ∈ s) : s = {emptyClass Z S} := by
  ext k
  rw [emptyClass_unique k]
  simp [h]

variable (C : CoefficientFamilies.{u,v,w,r} D)

/-- The unit leaves the invariant elliptic coefficient unchanged on its index set. -/
theorem aEllS_emptyUnit (e : D.Γ) (he : e ∈ D.Γell) :
    (emptyIndexed D).aEllS C (emptyUnit D) e = C.aEll e := by
  have hk : emptyClass Z S ∈ (empty D).ellipticClasses :=
    ⟨e, e, by rw [(emptyIndexed D).pair_eq, emptyIndexed_product]; simp, he⟩
  rw [Indexed.aEllS, emptyClass_set hk, finsum_mem_singleton,
    unramifiedOrbital_emptyUnit, mul_one, emptyIndexed_product]

/-- The unit leaves the endoscopic elliptic coefficient unchanged on its index set. -/
theorem aEndEllS_emptyUnit (e : D.Γ) (he : e ∈ C.ΓEell) :
    (emptyIndexed D).aEndEllS C (emptyUnit D) e = C.aEndEll e := by
  have hk : emptyClass Z S ∈ (emptyIndexed D).endoscopicEllipticClasses C := ⟨e, he⟩
  rw [Indexed.aEndEllS, emptyClass_set hk, finsum_mem_singleton,
    unramifiedOrbital_emptyUnit, mul_one, emptyIndexed_product]

/-- The unit leaves the residual elliptic coefficient unchanged on the extended basis. -/
theorem bEllS_emptyUnit (h : G.toMultipleGroup.IsQuasiSplit) (d : D.ΔE) (hd : d ∈ C.ΔEell) :
    (emptyIndexed D).bEllS C h (emptyUnit D) d = C.bEll h d := by
  let l₀ : (emptyIndexed D).Stable := emptyClass Z S
  have hk : (emptyIndexed D).endoscopicStableClasses C = {l₀} :=
    emptyClass_set (s := (emptyIndexed D).endoscopicStableClasses C) ⟨d, hd⟩
  rw [Indexed.bEllS, hk, finsum_mem_singleton,
    stableUnramifiedOrbital_emptyUnit, mul_one, emptyIndexed_productE]

end UnramifiedProduct

end Langlands.Stabilization.Geometric.GlobalCentralTorus
