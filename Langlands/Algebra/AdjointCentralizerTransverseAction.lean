import Langlands.Algebra.ReductiveAdjointJordanDecomposition
import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# The transverse action for a semisimple adjoint centralizer

The adjoint range of a semisimple element is complementary to its centralizer.
At a point with that semisimple part, the adjoint endomorphism is invertible
on the transverse range.
-/

noncomputable section

open Function LieAlgebra Module Set

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The subalgebra consisting of the elements commuting with a given element. -/
def adjointCentralizer (s : L) : LieSubalgebra K L where
  toSubmodule := (LieAlgebra.ad K L s).ker
  lie_mem' := by
    intro x y hx hy
    change ⁅s, x⁆ = 0 at hx
    change ⁅s, y⁆ = 0 at hy
    change ⁅s, ⁅x, y⁆⁆ = 0
    rw [leibniz_lie, hx, hy, zero_lie, lie_zero, zero_add]

@[simp]
theorem mem_adjointCentralizer_iff (s x : L) :
    x ∈ adjointCentralizer (K := K) s ↔ ⁅s, x⁆ = 0 := Iff.rfl

private theorem commute_ad_of_mem_centralizer {s x : L} (hx : x ∈ adjointCentralizer (K := K) s) :
    Commute (LieAlgebra.ad K L s) (LieAlgebra.ad K L x) := by
  have h := congrArg (LieAlgebra.ad K L) ((mem_adjointCentralizer_iff (K := K) s x).mp hx)
  rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h
  exact h

private theorem mapsTo_ad_range {s x : L} (h : Commute (LieAlgebra.ad K L s) (LieAlgebra.ad K L x)) :
    MapsTo (LieAlgebra.ad K L x) (LieAlgebra.ad K L s).range (LieAlgebra.ad K L s).range := by
  rintro _ ⟨y, rfl⟩
  exact ⟨LieAlgebra.ad K L x y, LinearMap.congr_fun h.eq y⟩

/-- The action of the centralizer on the ambient adjoint range. -/
def adjointCentralizerTransverseAction (s : L) :
    adjointCentralizer (K := K) s →ₗ[K] End K (LieAlgebra.ad K L s).range where
  toFun x := (LieAlgebra.ad K L (x : L)).restrict (mapsTo_ad_range (commute_ad_of_mem_centralizer x.2))
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact add_lie (x : L) (y : L) (v : L)
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact smul_lie c (x : L) (v : L)

@[simp]
theorem coe_adjointCentralizerTransverseAction_apply {s : L}
    (x : adjointCentralizer (K := K) s) (v : (LieAlgebra.ad K L s).range) :
    (adjointCentralizerTransverseAction s x v : L) = ⁅(x : L), (v : L)⁆ := rfl

variable [FiniteDimensional K L]

/-- For a semisimple endomorphism, the ordinary kernel and range are complementary. -/
theorem isCompl_ker_range_of_isSemisimple {f : End K L} (hf : f.IsSemisimple) :
    IsCompl f.ker f.range := by
  have hk : f.ker ∈ f.invtSubmodule := by
    intro x hx
    have hx' : f x = 0 := hx
    change f (f x) = 0
    rw [hx', map_zero]
  obtain ⟨W, hW, hc⟩ := Module.End.isSemisimple_iff.mp hf f.ker hk
  have hle : f.range ≤ W := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ f.ker ⊔ W := hc.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, show f z = 0 from hz, zero_add]
    exact hW hw
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr (hc.disjoint.mono_right hle)
  rw [add_comm, f.finrank_range_add_finrank_ker]

theorem isCompl_adjointCentralizer_range {s : L} (hs : (LieAlgebra.ad K L s).IsSemisimple) :
    IsCompl (adjointCentralizer (K := K) s).toSubmodule (LieAlgebra.ad K L s).range :=
  isCompl_ker_range_of_isSemisimple hs

theorem finrank_adjointCentralizer_lt {s : L} (hs : LieAlgebra.ad K L s ≠ 0) :
    finrank K (adjointCentralizer (K := K) s) < finrank K L := by
  change finrank K (LieAlgebra.ad K L s).ker < finrank K L
  exact Submodule.finrank_lt (fun h => hs (LinearMap.ker_eq_top.mp h))

/-- The semisimple endomorphism acts invertibly on its own range. -/
theorem isUnit_adjointCentralizerTransverseAction_self {s : L}
    (hs : (LieAlgebra.ad K L s).IsSemisimple) :
    IsUnit (adjointCentralizerTransverseAction (K := K) s
      ⟨s, (mem_adjointCentralizer_iff (K := K) s s).mpr (lie_self s)⟩) := by
  let f := LieAlgebra.ad K L s
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply Subtype.ext
  have hvK : (v : L) ∈ f.ker := congrArg Subtype.val hv
  exact (Submodule.disjoint_def.mp (isCompl_ker_range_of_isSemisimple hs).disjoint) _ hvK v.2

variable [PerfectField K] [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

/-- The original point, viewed in the centralizer of its semisimple component. -/
def adjointJordanCentralizerPoint (x : L) :
    adjointCentralizer (K := K) (adjointJordanSemisimpleElement (K := K) x : L) :=
  ⟨x, lie_adjointJordanSemisimpleElement x⟩

/-- The adjoint endomorphism of the original point is invertible on the transverse range. -/
theorem isUnit_adjointCentralizerTransverseAction_jordan (x : L) :
    IsUnit (adjointCentralizerTransverseAction (adjointJordanSemisimpleElement (K := K) x : L)
      (adjointJordanCentralizerPoint (K := K) x)) := by
  let s : L := adjointJordanSemisimpleElement (K := K) x
  let n := adjointJordanNilpotentElement (K := K) x
  let s₀ : adjointCentralizer (K := K) s := ⟨s, lie_self s⟩
  let n₀ : adjointCentralizer (K := K) s := ⟨n, lie_adjointJordanSemisimpleElement_nilpotentElement x⟩
  let F := adjointCentralizerTransverseAction (K := K) s
  have hs : IsUnit (F s₀) :=
    isUnit_adjointCentralizerTransverseAction_self (isSemisimple_ad_adjointJordanSemisimpleElement x)
  have hcomm := commute_ad_of_mem_centralizer n₀.2
  have hn_range := mapsTo_ad_range hcomm
  have hs_range := mapsTo_ad_range (Commute.refl (LieAlgebra.ad K L s))
  have hn : IsNilpotent (F n₀) :=
    Module.End.isNilpotent.restrict hn_range (isNilpotent_ad_adjointJordanNilpotentElement (K := K) x)
  have hc : Commute (F n₀) (F s₀) :=
    LinearMap.restrict_commute hcomm.symm hn_range hs_range
  have hsum : adjointJordanCentralizerPoint (K := K) x = s₀ + n₀ :=
    Subtype.ext (adjointJordanSemisimpleElement_add_nilpotentElement x).symm
  change IsUnit (F (adjointJordanCentralizerPoint (K := K) x))
  rw [hsum, map_add]
  exact hn.isUnit_add_left_of_commute hs hc

end Langlands.Algebra
