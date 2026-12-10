import Langlands.Algebra.LieDerivationJordanParts
import Langlands.Algebra.ReductiveAdjointRank

/-!
# Adjoint Jordan decomposition in a reductive Lie algebra

The semisimple part of the adjoint endomorphism is inner on the derived ideal
and lifts to the same adjoint endomorphism on the full algebra.
-/

noncomputable section

open LieAlgebra Module Langlands.LinearAlgebra

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [PerfectField K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

local notation "Z" => LieAlgebra.center K L
local notation "S" => derivedSeries K L 1

private local instance : LieAlgebra.IsKilling K ↥(derivedSeries K L 1) :=
  (derivedCenterQuotientEquiv (K := K) (L := L)).symm.isKilling

private def derivedAdjointSemisimpleDerivation (x : L) : LieDerivation K S S :=
  semisimpleLieDerivation (LieDerivation.ad K S (derivedPart (K := K) x))

/-- The element of the derived ideal inducing the semisimple adjoint part. -/
def adjointJordanSemisimpleElement (x : L) : S :=
  (LieDerivation.IsKilling.exists_eq_ad (derivedAdjointSemisimpleDerivation (K := K) x)).choose

/-- The remaining element, which has nilpotent adjoint action. -/
def adjointJordanNilpotentElement (x : L) : L := x - (adjointJordanSemisimpleElement (K := K) x : L)

private theorem ad_adjointJordanSemisimpleElement_derived (x : L) :
    LieAlgebra.ad K S (adjointJordanSemisimpleElement (K := K) x) =
      jordanSemisimplePart (LieAlgebra.ad K S (derivedPart (K := K) x)) := by
  let s := adjointJordanSemisimpleElement (K := K) x
  have hs : LieDerivation.ad K S s = derivedAdjointSemisimpleDerivation (K := K) x :=
    (LieDerivation.IsKilling.exists_eq_ad (derivedAdjointSemisimpleDerivation (K := K) x)).choose_spec
  change LieAlgebra.ad K S s = _
  rw [← LieDerivation.coe_ad_apply_eq_ad_apply s, hs]
  change jordanSemisimplePart (LieDerivation.ad K S (derivedPart (K := K) x)).toLinearMap = _
  rw [LieDerivation.coe_ad_apply_eq_ad_apply]

omit [PerfectField K] in
private theorem ad_comp_derived_incl (x : L) :
    (LieAlgebra.ad K L x).comp (S).incl.toLinearMap =
      (S).incl.toLinearMap.comp (LieAlgebra.ad K S (derivedPart (K := K) x)) := by
  apply LinearMap.ext
  intro y
  change LieAlgebra.ad K L x (y : L) = ((⁅derivedPart (K := K) x, y⁆ : S) : L)
  rw [ad_eq_comp_derivedPart]
  change ((⁅derivedPart (K := K) x, derivedPart (K := K) (y : L)⁆ : S) : L) = _
  rw [derivedPart_coe]

/-- The chosen element induces the canonical semisimple part on the ambient algebra. -/
theorem ad_adjointJordanSemisimpleElement (x : L) :
    LieAlgebra.ad K L (adjointJordanSemisimpleElement (K := K) x : L) =
      jordanSemisimplePart (LieAlgebra.ad K L x) := by
  let A := LieAlgebra.ad K L x
  let B := LieAlgebra.ad K S (derivedPart (K := K) x)
  let s := adjointJordanSemisimpleElement (K := K) x
  let i := (S).incl.toLinearMap
  let j := (Z).incl.toLinearMap
  have hi : (jordanSemisimplePart A).comp i = i.comp (jordanSemisimplePart B) :=
    jordanSemisimplePart_intertwines i (ad_comp_derived_incl x)
  have hj : A.comp j = j.comp (0 : End K Z) := by
    apply LinearMap.ext
    intro z
    change ⁅x, (z : L)⁆ = 0
    exact z.2 x
  have hzero : jordanSemisimplePart (0 : End K Z) = 0 :=
    jordanSemisimplePart_eq_of_decomposition 0 0 0 (by simp) Module.End.isSemisimple_zero
      (Commute.refl _) (by simp)
  have hj' := jordanSemisimplePart_intertwines j hj
  rw [hzero, LinearMap.comp_zero] at hj'
  apply LinearMap.ext
  intro y
  let e := centerProdDerivedEquiv (K := K) (L := L)
  obtain ⟨⟨z, u⟩, rfl⟩ := e.surjective y
  change (LieAlgebra.ad K L (s : L)) (e (z, u)) = jordanSemisimplePart A (e (z, u))
  rw [centerProdDerivedEquiv_apply, map_add, map_add]
  have hz : jordanSemisimplePart A (z : L) = 0 := LinearMap.congr_fun hj' z
  have hs : LieAlgebra.ad K L (s : L) (u : L) = i (jordanSemisimplePart B u) := by
    have h := LinearMap.congr_fun (ad_comp_derived_incl (s : L)) u
    change LieAlgebra.ad K L (s : L) (u : L) = i (LieAlgebra.ad K S (derivedPart (s : L)) u) at h
    rw [derivedPart_coe, ad_adjointJordanSemisimpleElement_derived] at h
    exact h
  change ⁅(s : L), (z : L)⁆ + LieAlgebra.ad K L (s : L) (u : L) =
    jordanSemisimplePart A (z : L) + jordanSemisimplePart A (u : L)
  rw [z.2 (s : L), hz, zero_add, zero_add, hs]
  exact (LinearMap.congr_fun hi u).symm

theorem ad_adjointJordanNilpotentElement (x : L) :
    LieAlgebra.ad K L (adjointJordanNilpotentElement (K := K) x) =
      jordanNilpotentPart (LieAlgebra.ad K L x) := by
  rw [adjointJordanNilpotentElement, map_sub, ad_adjointJordanSemisimpleElement, jordanNilpotentPart]

theorem isSemisimple_ad_adjointJordanSemisimpleElement (x : L) :
    (LieAlgebra.ad K L (adjointJordanSemisimpleElement (K := K) x : L)).IsSemisimple := by
  rw [ad_adjointJordanSemisimpleElement]
  exact (jordanSemisimplePart_properties _).2.2.1

theorem isNilpotent_ad_adjointJordanNilpotentElement (x : L) :
    IsNilpotent (LieAlgebra.ad K L (adjointJordanNilpotentElement (K := K) x)) := by
  rw [ad_adjointJordanNilpotentElement]
  exact (jordanSemisimplePart_properties _).2.1

theorem lie_adjointJordanSemisimpleElement_nilpotentElement (x : L) :
    ⁅(adjointJordanSemisimpleElement (K := K) x : L), adjointJordanNilpotentElement (K := K) x⁆ = 0 := by
  let s := adjointJordanSemisimpleElement (K := K) x
  let n := adjointJordanNilpotentElement (K := K) x
  have h : Commute (LieAlgebra.ad K L (s : L)) (LieAlgebra.ad K L n) := by
    change Commute (LieAlgebra.ad K L (adjointJordanSemisimpleElement (K := K) x : L))
      (LieAlgebra.ad K L (adjointJordanNilpotentElement (K := K) x))
    rw [ad_adjointJordanSemisimpleElement, ad_adjointJordanNilpotentElement]
    exact (jordanSemisimplePart_properties _).2.2.2.symm
  have had : LieAlgebra.ad K L ⁅(s : L), n⁆ = 0 := by
    rw [LieHom.map_lie, Ring.lie_def, h.eq, sub_self]
  have hZ : ⁅(s : L), n⁆ ∈ Z := by
    intro y
    have hy : ⁅⁅(s : L), n⁆, y⁆ = 0 := LinearMap.congr_fun had y
    rw [← lie_skew y, hy, neg_zero]
  have hS : ⁅(s : L), n⁆ ∈ S := by
    rw [← lie_skew]
    exact (S).neg_mem ((S).lie_mem s.2)
  exact (Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint) _ hZ hS

theorem adjointJordanSemisimpleElement_add_nilpotentElement (x : L) :
    (adjointJordanSemisimpleElement (K := K) x : L) + adjointJordanNilpotentElement (K := K) x = x := by
  rw [adjointJordanNilpotentElement]; abel

theorem lie_adjointJordanSemisimpleElement (x : L) :
    ⁅(adjointJordanSemisimpleElement (K := K) x : L), x⁆ = 0 := by
  let s : L := adjointJordanSemisimpleElement (K := K) x
  calc
    ⁅s, x⁆ = ⁅s, s + adjointJordanNilpotentElement (K := K) x⁆ :=
      congrArg (fun y => ⁅s, y⁆) (adjointJordanSemisimpleElement_add_nilpotentElement x).symm
    _ = 0 := by
      rw [lie_add, lie_self, zero_add]
      exact lie_adjointJordanSemisimpleElement_nilpotentElement x

theorem ad_adjointJordanSemisimpleElement_eq_zero_iff (x : L) :
    LieAlgebra.ad K L (adjointJordanSemisimpleElement (K := K) x : L) = 0 ↔
      IsNilpotent (LieAlgebra.ad K L x) := by
  rw [ad_adjointJordanSemisimpleElement]
  constructor
  · intro h
    have hn := (jordanSemisimplePart_properties (LieAlgebra.ad K L x)).2.1
    rwa [jordanNilpotentPart, h, sub_zero] at hn
  · intro h
    exact jordanSemisimplePart_eq_of_decomposition _ _ 0 h Module.End.isSemisimple_zero
      (Commute.zero_right _) (add_zero _).symm

end Langlands.Algebra
