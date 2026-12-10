import Langlands.Algebra.ReductiveAdjointCentralizer
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! # The derived nilpotent remainder on an adjoint slice -/

noncomputable section

open LieAlgebra LieModule Langlands.LinearAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

local notation "H(" s ")" => adjointCentralizer (K := K) s
local notation "Z" => LieAlgebra.center K L
local notation "D" => LieAlgebra.derivedSeries K L 1

attribute [local instance] LieRing.ofAssociativeRing

/-- An adjoint-nilpotent element in the ambient derived ideal and in a
semisimple adjoint centralizer belongs to the centralizer's derived ideal. -/
theorem mem_derived_adjointCentralizer_of_isNilpotent_ad {s : L}
    (hs : (LieAlgebra.ad K L s).IsSemisimple) (x : H(s)) (hxD : (x : L) ∈ D)
    (hx : IsNilpotent (LieAlgebra.ad K L (x : L))) : x ∈ derivedSeries K (H(s)) 1 := by
  let C := LieAlgebra.center K (H(s))
  let D' := derivedSeries K (H(s)) 1
  let B := adjointCentralizerTraceForm (K := K) s
  have : LieAlgebra.IsKilling K (H(s) ⧸ C) := isKilling_adjointCentralizer_centerQuotient hs
  have hcompl := isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := H(s))
  have hx' : x ∈ C.toSubmodule ⊔ D'.toSubmodule :=
    hcompl.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨z, hz, n, hn, hzn⟩ := Submodule.mem_sup.mp hx'
  have hDx (y : H(s)) (hy : y ∈ C) : B x y = 0 := by
    have hxy : ⁅(x : L), (y : L)⁆ = 0 :=
      congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule K (H(s)) (H(s)) y).mp hy x)
    have hcomm : Commute (LieAlgebra.ad K L (x : L)) (LieAlgebra.ad K L (y : L)) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, hxy, map_zero]
    rw [adjointCentralizerTraceForm_apply, killingForm_apply_apply, ← Module.End.mul_eq_comp]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_right hx)).eq_zero
  have hderived (d : H(s)) (hd : d ∈ D') (y : H(s)) (hy : y ∈ C) : B d y = 0 := by
    have hspan : (D' : LieSubalgebra K (H(s))).toSubmodule ≤ LinearMap.ker (B.flip y) := by
      change ((derivedSeries K (H(s)) 1 : LieSubalgebra K (H(s))).toSubmodule) ≤ _
      rw [coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      apply LinearMap.mem_ker.mpr
      change LieModule.traceForm K (H(s)) L ⁅u, v⁆ y = 0
      rw [LieModule.traceForm_apply_lie_apply,
        (LieModule.mem_maxTrivSubmodule K (H(s)) (H(s)) y).mp hy v, map_zero]
    exact hspan hd
  have hDz (y : H(s)) : B z y = 0 := by
    have hy : y ∈ C.toSubmodule ⊔ D'.toSubmodule :=
      hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
    have hzc : B z c = 0 := by
      have he := hDx c hc
      rw [← hzn, map_add, LinearMap.add_apply, hderived n hn c hc, add_zero] at he
      exact he
    rw [map_add, hzc, zero_add]
    exact (LieModule.traceForm_comm K (H(s)) L z d).trans (hderived d hd z hz)
  have hZ : (z : L) ∈ Z := mem_center_of_adjointCentralizerTraceForm_eq_zero hs z hDz
  have hnD : (n : L) ∈ D := LieIdeal.derivedSeries_map_le (f := (H(s)).incl) 1
    (LieIdeal.mem_map (f := (H(s)).incl) hn)
  have hzD : (z : L) ∈ D := by
    have h := congrArg Subtype.val hzn
    change (z : L) + (n : L) = (x : L) at h
    rw [eq_sub_of_add_eq h]
    exact (D).sub_mem hxD hnD
  have hz0 : z = 0 := Subtype.ext ((Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint) _ hZ hzD)
  rw [← hzn, hz0, zero_add]
  exact hn

/-- The element inducing the semisimple adjoint part, with the original
central component included. -/
def adjointJordanSemisimpleWithCenter (x : L) : L :=
  x - (derivedPart (K := K) x : L) + (adjointJordanSemisimpleElement (K := K) x : L)

theorem ad_adjointJordanSemisimpleWithCenter (x : L) :
    LieAlgebra.ad K L (adjointJordanSemisimpleWithCenter (K := K) x) =
      jordanSemisimplePart (LieAlgebra.ad K L x) := by
  have hZ : x - (derivedPart (K := K) x : L) ∈ Z := by
    apply (centerQuotientLieHom_eq_zero_iff _).mp
    rw [coe_derivedPart, map_sub, centerQuotientLieHom_casimirDerivedProjection, sub_self]
  have h0 : LieAlgebra.ad K L (x - (derivedPart (K := K) x : L)) = 0 := by
    apply LinearMap.ext
    intro y
    change ⁅x - (derivedPart (K := K) x : L), y⁆ = 0
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K L L _).mp hZ y, neg_zero]
  rw [adjointJordanSemisimpleWithCenter, map_add, h0, zero_add, ad_adjointJordanSemisimpleElement]

theorem isSemisimple_ad_adjointJordanSemisimpleWithCenter (x : L) :
    (LieAlgebra.ad K L (adjointJordanSemisimpleWithCenter (K := K) x)).IsSemisimple := by
  rw [ad_adjointJordanSemisimpleWithCenter, ← ad_adjointJordanSemisimpleElement]
  exact isSemisimple_ad_adjointJordanSemisimpleElement x

theorem isNilpotent_ad_sub_adjointJordanSemisimpleWithCenter (x : L) :
    IsNilpotent (LieAlgebra.ad K L (x - adjointJordanSemisimpleWithCenter (K := K) x)) := by
  rw [map_sub, ad_adjointJordanSemisimpleWithCenter, ← ad_adjointJordanSemisimpleElement, ← map_sub]
  exact isNilpotent_ad_adjointJordanNilpotentElement x

/-- Every element is the sum of an element with semisimple adjoint action
and an adjoint-nilpotent element in the derived ideal of its centralizer. -/
theorem exists_adjointJordanDerivedCentralizerRemainder (x : L) :
    let s := adjointJordanSemisimpleWithCenter (K := K) x
    ∃ n : H(s), s + (n : L) = x ∧ n ∈ derivedSeries K (H(s)) 1 ∧
      IsNilpotent (LieAlgebra.ad K (H(s)) n) := by
  let s := adjointJordanSemisimpleWithCenter (K := K) x
  let s₀ : L := adjointJordanSemisimpleElement (K := K) x
  have had : LieAlgebra.ad K L s = LieAlgebra.ad K L s₀ :=
    (ad_adjointJordanSemisimpleWithCenter (K := K) x).trans
      (ad_adjointJordanSemisimpleElement (K := K) x).symm
  have hcomm : ⁅s, x - s⁆ = 0 := by
    rw [lie_sub, lie_self, sub_zero]
    have h := DFunLike.congr_fun had x
    exact h.trans (lie_adjointJordanSemisimpleElement x)
  let n : H(s) := ⟨x - s, (mem_adjointCentralizer_iff s _).mpr hcomm⟩
  have hnD : (n : L) ∈ D := by
    change x - (x - (derivedPart (K := K) x : L) + s₀) ∈ D
    rw [show x - (x - (derivedPart (K := K) x : L) + s₀) =
      (derivedPart (K := K) x : L) - s₀ by abel]
    exact (D).sub_mem (derivedPart (K := K) x).2 (adjointJordanSemisimpleElement (K := K) x).2
  have hn : IsNilpotent (LieAlgebra.ad K L (n : L)) := isNilpotent_ad_sub_adjointJordanSemisimpleWithCenter x
  have hs : (LieAlgebra.ad K L s).IsSemisimple := isSemisimple_ad_adjointJordanSemisimpleWithCenter x
  exact ⟨n, by change s + (x - s) = x; abel,
    mem_derived_adjointCentralizer_of_isNilpotent_ad hs n hnD hn,
    (H(s)).isNilpotent_ad_of_isNilpotent_ad hn⟩

end Langlands.Algebra
