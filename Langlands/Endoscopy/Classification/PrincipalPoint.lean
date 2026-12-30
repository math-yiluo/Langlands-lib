import Langlands.Endoscopy.Classification.PrincipalCycle
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Hecke.IntegratedConvolution
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The normalized principal character at degree zero -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis MeasureTheory BaseChange
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

theorem Transfers.negative_degree_zero (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) :
    (D.choice x 0).neg.key.G.degree = 0 := by
  rw [← B.degree, (D.choice x 0).neg.eq, (D.choice x 0).neg.factor.twisted]
  simp [ECR.Parameter.minus, ECR.Catalog.dimension]

namespace PrincipalData
variable (L : B.PrincipalData.{u,v,w,i,g,r,o,a} x)

/-- Coordinates for the principal group and the volume and extension
normalizations needed when the standard degree is zero. -/
structure PointChart where
  F : Type l
  [field : Field F]
  matrix : L.glGroup.X ≃* Matrix.GeneralLinearGroup (Fin x.G.degree) F
  mass : L.glGroup.haar Set.univ = 1
  fixed : ∃ v : L.glGroup.model L.rep, v ≠ 0 ∧ L.extension v = v

attribute [instance] PointChart.field

namespace PointChart
variable {L} (P : L.PointChart.{u,v,w,i,g,r,o,a,l})
include P

theorem singleton (hz : x.G.degree = 0) : Subsingleton L.glGroup.X := by
  have h : Subsingleton (Matrix.GeneralLinearGroup (Fin x.G.degree) P.F) := by
    rw [hz]
    infer_instance
  exact P.matrix.injective.subsingleton

private theorem rank_one (hz : x.G.degree = 0) {v : L.glGroup.model L.rep}
    (hv : v ≠ 0) (e : L.extension v = v) (ℓ : Module.Dual ℂ (L.glGroup.model L.rep))
    (hℓ : ℓ v = 1) : L.extension.toLinearMap = (FiniteRankEnd.rankOne ℓ v).val := by
  let M := L.extension.toLinearMap - (FiniteRankEnd.rankOne ℓ v).val
  let T : L.model.IntertwiningMap L.model := ⟨M, fun z ↦ by
    rw [@Subsingleton.elim _ (P.singleton hz) z 1, map_one]
    rfl⟩
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism L.model L.rep.property
    L.rep.val.exists_eq.choose_spec.choose T
  have he (w : L.glGroup.model L.rep) : M w = c • w :=
    congrArg (fun f : L.model.IntertwiningMap L.model ↦ f w) hc
  have hzero : M v = 0 := by
    change L.extension v - ℓ v • v = 0
    rw [e,hℓ,one_smul,sub_self]
  have hc0 : c = 0 := (smul_eq_zero.mp ((he v).symm.trans hzero)).resolve_right hv
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro w
  exact (he w).trans (by rw [hc0, zero_smul]; rfl)

theorem character_eq (hz : x.G.degree = 0) (f : SchwartzBruhat L.glGroup.X) :
    L.character f = f 1 := by
  let _ := P.singleton hz
  let H : OpenSubgroup L.glGroup.X := ⊤
  have hH : IsCompact (H : Set L.glGroup.X) := Set.finite_univ.isCompact
  let e := Hecke.TestFunction.subgroupIndicator H hH
  have hf : f = f 1 • e := by
    apply Hecke.TestFunction.ext
    intro z
    rw [Subsingleton.elim z 1]
    change f 1 = f 1 * e 1
    simp [e, H, Hecke.TestFunction.subgroupIndicator_apply]
  have hact (w : L.glGroup.model L.rep) :
      Hecke.integratedAction L.glGroup.haar L.model L.rep.property.1 e w = w := by
    have hw : w ∈ fixedVectors L.model H.toSubgroup := by
      intro z
      change L.model z.val w = w
      rw [Subsingleton.elim z.val 1, map_one]
      rfl
    have ht := Hecke.integratedAction_subgroupIndicator_of_fixed L.glGroup.haar L.model
      L.rep.property.1 H hH hw
    simpa only [show (H : Set L.glGroup.X) = Set.univ from rfl, P.mass, ENNReal.toReal_one,
      Complex.ofReal_one, one_smul] using ht
  obtain ⟨v,hv,hfix⟩ := P.fixed
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  have he : L.character e = 1 := by
    rw [character, twistedDistribution_apply, ← hℓ, ← FiniteRankEnd.trace_rankOne ℓ v]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change Hecke.integratedAction L.glGroup.haar L.model L.rep.property.1 e
      (L.extension.toLinearMap w) = _
    rw [hact, P.rank_one hz hv hfix ℓ hℓ]
  calc
    L.character f = L.character (f 1 • e) := congrArg L.character hf
    _ = f 1 := by rw [map_smul, he, smul_eq_mul, mul_one]

end PointChart
end PrincipalData
end Langlands.Endoscopy.Classification.PacketTable
