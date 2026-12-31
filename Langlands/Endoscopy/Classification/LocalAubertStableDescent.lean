import Langlands.Endoscopy.Classification.LocalAubertIndicatorRows
import Langlands.Endoscopy.Classification.LocalReferenceSymmetry

/-! Principal orbital forms descend through the kernel of the stable chart.
Finite symmetry averaging produces a simultaneous projected class. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer Orbital
open scoped Classical
set_option autoImplicit false
universe u v w i g r o a l b d

private theorem value_average {V : Type*} [AddCommGroup V] [Module ℂ V]
    (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G] (L : V →ₗ[ℂ] ℂ) (x : V) (z : ℂ)
    (h : ∀ σ ∈ G, L (σ x) = z) : L (GeometricTransfer.average G x) = z := by
  let _ := Fintype.ofFinite G
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc (σ : G) : L (σ.val.toLinearMap x) = z := h σ.val σ.property
  simp only [GeometricTransfer.average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ hn z

namespace Side.TwistRows
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {M : Multiset B.C.Block}
    {p q : B.Side x M} (Y : p.TwistRows.{u,v,w,i,g,r,o,a,l} q D)
    {I : Type g} {row : I → (B.group q.key).ConjugacyRow}
    (Z : q.PrincipalChart.{u,v,w,i,g,r,o,a,b,b,d} D row)
    (T : Z.A.stable.Test →ₗ[ℂ] SchwartzBruhat (connected (B.group q.key)).X)
    (ht : ∀ t, restrict (B.group q.key) (q.atKey rfl (Z.target t)).val = T t)

include ht in
theorem kernel_le (R : D.PrincipalRows q.key) (hR : D.PresentsRows q.key R)
    (S : R) : Z.A.stable.kernel ≤ LinearMap.ker (S.val.stableForm.comp T) := by
  have zero (t : Z.A.stable.Test) (hv : t ∈ Z.A.stable.kernel) :
      S.val.glForm (Z.source 0) = S.val.stableForm (T t) := by
    have m := (Z.realizes 0 t).mpr (by
      intro j
      rw [map_zero]
      have incl : Z.A.stable.kernel ≤ LinearMap.ker (Z.A.stable.orbital j.val) :=
        iInf_le (fun k => LinearMap.ker (Z.A.stable.orbital k)) j.val
      exact incl hv)
    rw [← ht]
    exact (S.val.matches_iff _ _).mp ((hR _ _).mp m _ S.property)
  intro t ht'
  change S.val.stableForm (T t) = 0
  rw [← zero t ht', zero 0 (Submodule.zero_mem _), map_zero, map_zero]

/-- The principal sums for any presentation are insensitive to the choice
of test representing the stable class. -/
def descended : Y.StableValues Z where
  read R := Z.A.stable.kernel.liftQ ((Y.partner R).val.stableForm.comp T)
    (kernel_le Z T ht Y.target Y.second (Y.partner R))
  eval R t := by
    rw [ht]
    rfl

variable [Finite (Z.A.F.aut (Z.A.F.top Z.A.e))]

/-- Take the average only after passing from the transported test to its
stable class. -/
def averageClass (U : SchwartzBruhat (connected (B.group p.key)).X →ₗ[ℂ] Z.A.stable.Test) :
    SchwartzBruhat (connected (B.group p.key)).X →ₗ[ℂ] Z.A.stable.Q :=
  (GeometricTransfer.average (Z.A.F.aut (Z.A.F.top Z.A.e))).comp (Z.A.stable.classOf.comp U)

/-- A separate representative can be used at each principal row and
each symmetry. The resulting class is common to all the rows. -/
def averagedGenerators
    (proj : Z.A.LocalProjection) (symm : Z.A.RestrictionSymmetry)
    (U : SchwartzBruhat (connected (B.group p.key)).X →ₗ[ℂ] Z.A.stable.Test)
    (compare : ∀ h ∈ indicators Set.univ, ∀ R : Y.source, ∀ σ ∈ Z.A.F.aut (Z.A.F.top Z.A.e),
      ∃ t, Z.A.stable.classOf t = σ (Z.A.stable.classOf (U h)) ∧
        R.val.stableForm h = (Y.ratio R : ℂ) * (Y.partner R).val.stableForm (T t)) :
    (Y.descended Z T ht).Generators := by
  refine (Y.descended Z T ht).onIndicators (fun δ => (Z.read δ).comp (averageClass Z U)) proj ?_
  intro h hh
  refine ⟨averageClass Z U h, Z.A.conditions_of_fixed symm ?_, ?_, fun _ => rfl⟩
  · exact fun σ hσ => GeometricTransfer.average_fixed _ σ hσ _
  · intro R
    let L := (Y.ratio R : ℂ) • (Y.descended Z T ht).read R
    symm
    apply value_average (Z.A.F.aut (Z.A.F.top Z.A.e)) L (Z.A.stable.classOf (U h))
    intro σ hσ
    obtain ⟨t,e,eq⟩ := compare h hh R σ hσ
    rw [← e, eq]
    rfl

end Side.TwistRows
end Langlands.Endoscopy.Classification.PacketTable
