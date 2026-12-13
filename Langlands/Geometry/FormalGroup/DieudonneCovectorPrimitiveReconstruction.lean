import Langlands.Algebra.PTorsionHopf.PrimitiveExtension
import Langlands.Geometry.FormalGroup.DieudonneCovectorCoordinateRecursion
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineReconstruction
import Langlands.Geometry.FormalGroup.DieudonneCovectorVerschiebungKernel
import Langlands.GroupScheme.Rational.PTorsionHopfCoordinates

/-! # Affine reconstruction for vanishing Verschiebung -/

noncomputable section

universe u

namespace Langlands.DieudonneCovectors

open WittCovector Algebra.PTorsionHopf

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
attribute [local instance] Full.residueModule

private theorem single_teich (R : Type u) [CommRing R] [CharP R p] [Algebra k R]
    (c : k) (x : R) : Full.single p k R (c • x) =
      WittVector.teichmuller p c • Full.single p k R x := by
  rw [← map_smul]
  change _ = Full.single p k R ((WittVector.teichmuller p c).coeff 0 • x)
  rw [WittVector.teichmuller_coeff_zero]

private theorem eq_single_of_V_zero {R : Type u} [CommRing R] [CharP R p] [Algebra k R]
    (x : Full p R) (hx : Full.verschiebung (k := k) x = 0) :
    Full.single p k R (x.coeff 0) = x := by
  apply Full.ext
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Full.single_coeff, ite_eq_right (Nat.succ_ne_zero i)]
    exact (congrArg (fun y : Full p R => y.coeff i) hx).symm

section Restriction

variable {A : Type u} [CommRing A] [Bialgebra k A] [CharP A p]
  {B : Type u} [CommRing B] [Algebra k B] [CharP B p]

local notation "M" => primitives p k A
local notation "P" => primitiveElements k A

/-- The covector supported in degree zero associated to an ordinary primitive. -/
def singlePrimitive (x : P) : M :=
  ⟨Full.single p k A x.val, (single_mem_primitives_iff k A p x.val).mpr x.property⟩

variable (g : (primitives p k A) →ₗ[WittVector p k] Full p B)
  (hF : ∀ x : (primitives p k A), g (frobenius p k A x) = Full.frobenius (k := k) (R := B) (g x))
  (hV : ∀ x : (primitives p k A), g (verschiebung p k A x) = Full.verschiebung (k := k) (R := B) (g x))

include hV in
private theorem single_g (x : P) :
    Full.single p k B ((g (singlePrimitive p k x)).coeff 0) = g (singlePrimitive p k x) := by
  apply eq_single_of_V_zero p k
  rw [← hV]
  have he : verschiebung p k A (singlePrimitive p k x) = 0 := by
    apply Subtype.ext
    apply Full.ext
    intro i
    change (Full.single p k A x.val).coeff (i + 1) = 0
    simp
  rw [he, map_zero]

/-- Restrict a Verschiebung intertwiner to the ordinary primitives and take
its coefficient in degree zero. -/
def primitiveRestriction (hv : ∀ x : M, g (verschiebung p k A x) =
    Full.verschiebung (k := k) (R := B) (g x)) : P →ₗ[k] B where
  toFun x := (g (singlePrimitive p k x)).coeff 0
  map_add' x y := by
    apply Full.single_injective p k B
    rw [map_add, single_g p k g hv, single_g p k g hv, single_g p k g hv, ← map_add]
    exact congrArg g (Subtype.ext ((Full.single p k A).map_add x.val y.val))
  map_smul' c x := by
    apply Full.single_injective p k B
    change _ = Full.single p k B (c • _)
    rw [single_teich, single_g p k g hv, single_g p k g hv, ← map_smul]
    exact congrArg g (Subtype.ext (single_teich p k A c x.val))

include hF hV in
theorem primitiveRestriction_pow (x : P) :
    ∃ y : P, (y : A) = (x : A) ^ p ∧
      primitiveRestriction p k g hV y = primitiveRestriction p k g hV x ^ p := by
  have he : Full.single p k A (x.val ^ p) = (frobenius p k A (singlePrimitive p k x)).val := by
    apply Full.ext
    intro i
    change _ = (Full.single p k A x.val).coeff i ^ p
    by_cases hi : i = 0 <;> simp [hi, (Fact.out : p.Prime).ne_zero]
  let y : P := ⟨x.val ^ p, (single_mem_primitives_iff k A p _).mp
    (he.symm ▸ (frobenius p k A (singlePrimitive p k x)).property)⟩
  refine ⟨y, rfl, ?_⟩
  have hy : singlePrimitive p k y = frobenius p k A (singlePrimitive p k x) := Subtype.ext he
  change (g (singlePrimitive p k y)).coeff 0 = (g (singlePrimitive p k x)).coeff 0 ^ p
  rw [hy, hF, Full.frobenius_coeff]

variable [Coalgebra.IsCocomm k A] [Module.Finite k A]

/-- Vanishing of the dual `p`-th power on the augmentation ideal forces
every positive coordinate of a primitive covector to vanish. -/
theorem singlePrimitive_surjective
    (h : ∀ ξ ∈ augIdeal (k := k) (A := A), ξ ^ p = 0) :
    Function.Surjective (singlePrimitive p k (A := A)) := by
  intro x
  have hx : Full.verschiebung (k := k) x.val = 0 := by
    apply Full.ext
    intro i
    change x.val.coeff (i+1) = 0
    have ha : x.val.coeff (i+1) ∈ killedBy (augIdeal (k := k)) := by
      intro ξ hξ
      rw [verschiebung_coeff_eq_coordinateVerschiebung p k, coordinateVerschiebung_pairing, h ξ hξ]
      exact map_zero (frobeniusEquiv k p).symm
    have hc : Coalgebra.counit (R := k) (x.val.coeff (i+1)) = 0 :=
      counit_coeff_eq_zero p k x (i+1)
    exact (eq_counit_smul_one_of_mem_killedBy ha).trans (by rw [hc, zero_smul])
  have he := eq_single_of_V_zero p k x.val hx
  exact ⟨⟨x.val.coeff 0, (single_mem_primitives_iff k A p _).mp (he.symm ▸ x.property)⟩,
    Subtype.ext he⟩

include hF hV in
theorem existsUnique_of_dual_pow_zero
    (h : ∀ ξ ∈ augIdeal (k := k) (A := A), ξ ^ p = 0) :
    ∃! a : A →ₐ[k] B, ∀ x : M, Full.map a x.val = g x := by
  have hgen : Algebra.adjoin k (P : Set A) = ⊤ := by
    have hs : (P : Set A) = {x : A | Bialgebra.IsPrimitiveElem k x} :=
      Set.ext (mem_primitiveElements_iff k A)
    rw [hs]
    exact adjoin_primitive_eq_top p h
  have he (a : A →ₐ[k] B) :
      (∀ x : M, Full.map a x.val = g x) ↔
        ∀ x : P, a x = primitiveRestriction p k g hV x := by
    have hx (x : P) :
        Full.map a (singlePrimitive p k x).val = g (singlePrimitive p k x) ↔
          a x = primitiveRestriction p k g hV x := by
      change Full.map a (Full.single p k A x.val) = _ ↔ _
      rw [Full.map_single]
      refine Iff.trans ?_ (Full.single_injective p k B).eq_iff
      exact iff_of_eq (congrArg (fun z => Full.single p k B (a x) = z)
        (single_g p k g hV x).symm)
    exact ⟨fun ha x => (hx x).mp (ha _), fun ha x => by
      obtain ⟨y, rfl⟩ := singlePrimitive_surjective p k h x
      exact (hx y).mpr (ha y)⟩
  simp_rw [he]
  exact existsUnique_algHom_of_primitive p (primitiveRestriction p k g hV)
    (fun x => (mem_primitiveElements_iff k A _).mp x.property)
    (primitiveRestriction_pow p k g hF hV) hgen

end Restriction

open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual

attribute [local instance] coordinateCharP

/-- Reconstruction for finite groups with trivial Verschiebung, expressed
by the `p`-th convolution power on the augmentation ideal of the dual. -/
theorem hasAffinePointReconstruction_of_dual_pow_zero (T : FinitePGroupScheme p k)
    (h : ∀ ξ ∈ augIdeal (k := k) (A := hopfAlgebra T.G.toGrp), ξ ^ p = 0) :
    HasAffinePointReconstruction p k T := by
  let : Module.Finite k (hopfAlgebra T.G.toGrp) := hopfAlgebra_finite T.G.toGrp
  let : Coalgebra.IsCocomm k (hopfAlgebra T.G.toGrp) := hopfAlgebra_isCocomm T.G.toGrp
  intro B _ _ _ g hF hV
  exact existsUnique_of_dual_pow_zero p k g hF hV h

end Langlands.DieudonneCovectors
