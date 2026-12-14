import Langlands.Shimura.PEL.HarrisKottwitzIntegralGenerator
import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Integral generators detected on a spanning family of operators -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module IsLocalRing
open scoped Matrix
set_option quotPrecheck false
variable {O J A M : Type} [CommRing O] [IsDomain O] [Field J] [Algebra O J]
    [Ring A] [Algebra J A] [Algebra O A] [IsScalarTower O J A]
    [AddCommGroup M] [Module J M] [Module O M] [IsScalarTower O J M]
    (ρ : A →ₐ[J] Module.End J M) (T : Subalgebra O A) (N : Submodule O M)
    (hN : ∀ a ∈ T, ∀ x ∈ N, ρ a x ∈ N)

/-- The order representation on a stable lattice. -/
def orderAction : T →ₐ[O] Module.End O N where
  toFun a := ((ρ a.val).restrictScalars O).restrict (hN a.val a.property)
  map_zero' := by ext x; change ρ 0 x.val = 0; rw [map_zero]; rfl
  map_add' a b := by
    ext x; change ρ (a.val+b.val) x.val = _; rw [map_add]; rfl
  map_one' := by ext x; change ρ 1 x.val = x.val; rw [map_one]; rfl
  map_mul' a b := by
    ext x; change ρ (a.val*b.val) x.val = _; rw [map_mul]; rfl
  commutes' c := by
    ext x
    change ρ (algebraMap O A c) x.val = c • x.val
    rw [IsScalarTower.algebraMap_apply O J A, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, IsScalarTower.algebraMap_smul]

variable {R : Type} (a : R → A) (hT : T.toSubmodule = Submodule.span O (Set.range a))
    (ha : ∀ r, ∀ x ∈ N, ρ (a r) x ∈ N)
omit [IsDomain O] in
include hT ha in
theorem stable_of_span : ∀ t ∈ T, ∀ x ∈ N, ρ t x ∈ N := by
  intro t ht x hx
  change t ∈ T.toSubmodule at ht
  rw [hT] at ht
  induction ht using Submodule.span_induction with
  | mem t h => obtain ⟨r,rfl⟩ := h; exact ha r x hx
  | zero => rw [map_zero]; exact N.zero_mem
  | add s t _ _ hs ht => rw [map_add]; exact N.add_mem hs ht
  | smul c t _ ht =>
    rw [← IsScalarTower.algebraMap_smul J c t, map_smul, LinearMap.smul_apply,
      IsScalarTower.algebraMap_smul]
    exact N.smul_mem c ht

variable [IsTorsionFree O J] {I : Type} [Fintype I] [DecidableEq I] (b : Basis I J M)
local notation "Λ" => Submodule.span O (Set.range b)

/-- A spanning geometric orbit for the given operators produces an actual
integral generator under the order they span. -/
def orderGenerator (hT : T.toSubmodule = Submodule.span O (Set.range a)) [IsLocalRing O] [Finite (ResidueField O)]
    (ha : ∀ r, ∀ x ∈ Λ, ρ (a r) x ∈ Λ)
    (D : R → Matrix I I O) (hD : ∀ r i j, algebraMap O J (D r i j) = b.repr (ρ (a r) (b j)) i)
    {k : Type} [Field k] (τ : O →+* k) [IsLocalHom τ]
    (halg : letI := (ResidueField.lift τ).toAlgebra; Algebra.IsAlgebraic (ResidueField O) k)
    (v : I → k) (hv : Submodule.span k (Set.range fun r : R => (D r).map τ *ᵥ v) = ⊤) :
    {w : M // ∀ y, y ∈ Λ ↔ ∃ z ∈ T, ρ z w = y} := by
  have hs := stable_of_span ρ T Λ a hT ha
  let f := orderAction ρ T Λ hs
  let c := b.restrictScalars O
  have hm (r : R) : a r ∈ T := by
    change a r ∈ T.toSubmodule
    rw [hT]
    exact Submodule.subset_span (Set.mem_range_self _)
  have he (r : R) : LinearMap.toMatrix c c (f ⟨a r,hm r⟩) = D r := by
    ext i j
    apply FaithfulSMul.algebraMap_injective O J
    rw [LinearMap.toMatrix_apply, hD, Basis.restrictScalars_repr_apply]
    change b.repr (ρ (a r) (c j).val) i = _
    rw [Basis.restrictScalars_apply]
  have hspan : Submodule.span k (Set.range fun z : T =>
      (LinearMap.toMatrix c c (f z)).map τ *ᵥ v) = ⊤ := by
    apply top_unique
    rw [← hv]
    apply Submodule.span_mono
    rintro _ ⟨r,rfl⟩
    exact ⟨⟨a r,hm r⟩, by dsimp only; rw [he]⟩
  let w := basisGenerator τ c f v hspan halg
  refine ⟨w.val.val, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨z,hz⟩ := w.property ⟨y,hy⟩
    exact ⟨z.val,z.property,congrArg Subtype.val hz⟩
  · rintro ⟨z,hz,rfl⟩
    exact hs z hz _ w.val.property

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
