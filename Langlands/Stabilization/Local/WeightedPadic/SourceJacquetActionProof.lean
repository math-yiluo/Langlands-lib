import Langlands.Stabilization.Local.WeightedPadic.SourceJacquetAction
import Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
import Langlands.Representation.Exponents.LeviJacquetFiniteLengthProof
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionEmbedding

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj MonoidAlgebra

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open Aubert.General Aubert.General.RepresentedParabolic
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  (Q : SourceLevi M N) (π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G))

local notation "G₀" => rationalPoints M.G
local notation "N₀" => rationalPoints N.G
local notation "α₀" => rationalPoints.mapEquiv M.α
local notation "β₀" => rationalPoints.mapEquiv N.α

private theorem unnormalized (hπ : π.HasFiniteLength) :
    let U := Q.L.chart.U
    let q := Jacquet.mk π.representation U
    ∃ σ : Representation ℂ N₀ (Jacquet.Coinvariants π.representation U),
      IsAdmissible σ ∧ IsFiniteLength ℂ[N₀] σ.asModule ∧
      ∀ m v, σ m (q v) = q (π.representation (Q.L.chart.i m) v) := by
  let : NonarchimedeanGroup G₀ := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  dsimp only
  rw [Q.L.range]
  let U := pointImage (Q.L.radical ≫ Q.L.incl)
  let H := pointImage (Q.L.levi ≫ Q.L.incl)
  have hU : IsClosed (U : Set G₀) := isClosed_pointImage_comp Q.L.incl Q.L.radical
    Q.L.parabolic.isClosedSubgroup Q.L.unipotent.1.isClosedSubgroup
  have hn : H ≤ Subgroup.normalizer U :=
    pointImage_le_normalizer Q.L.incl Q.L.levi Q.L.radical Q.L.unipotent
  let e := leviPointsEquiv Q.L.incl Q.L.levi Q.L.parabolic Q.L.rational
  let σ := (Jacquet.action π.representation U H hn).comp e.toMonoidHom
  let δ := (HaarModulus.closedInverseHalfCharacter U hU H hn).comp e.toMonoidHom
  have hδ : IsOpen (δ.ker : Set N₀) :=
    (HaarModulus.isOpen_ker_closedInverseHalfCharacter U hU H hn).preimage e.continuous
  let J := (leviJacquetFunctor Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic
    Q.L.unipotent Q.L.rational Q.L.decomposition).obj π
  have hJ : J.HasFiniteLength := leviJacquetFiniteLength F M.G M.D.reductive _ _ _ Q.L.incl
    Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition π hπ
  have hJa : J.IsAdmissible := rationalPointsFiniteLengthAdmissible F N.G N.D.reductive J hJ
  let E : J.representation.Equiv (Langlands.twist δ σ) :=
    SmoothRep.pullbackEquiv e (normalizedJacquetOrdinaryEquiv U H hU hn π)
  have hlen : IsFiniteLength ℂ[N₀] (Langlands.twist δ σ).asModule :=
    hJ.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      E.toIntertwiningMap) E.toLinearEquiv.surjective
  refine ⟨σ, (isAdmissible_twist_iff δ σ hδ).mp (isAdmissible_of_equiv E hJa),
    (finiteLength_twist_iff δ σ).mp hlen, ?_⟩
  intro m v
  rw [Q.L.points]
  rfl

private theorem root_ne (m : N₀) : (Q.L.chart.root m : ℂ) ≠ 0 := by
  exact_mod_cast (Q.L.chart.positive m).ne'

private def ratio : N₀ →* ℂˣ where
  toFun m := Units.mk0 ((Q.L.chart.root 1 : ℂ) / (Q.L.chart.root m : ℂ))
    (div_ne_zero (root_ne Q 1) (root_ne Q m))
  map_one' := Units.ext (div_self (root_ne Q 1))
  map_mul' m n := by
    apply Units.ext
    change (Q.L.chart.root 1 : ℂ) / Q.L.chart.root (m * n) =
      ((Q.L.chart.root 1 : ℂ) / Q.L.chart.root m) * ((Q.L.chart.root 1 : ℂ) / Q.L.chart.root n)
    have h : (Q.L.chart.root (m * n) : ℂ) * Q.L.chart.root 1 =
        (Q.L.chart.root m : ℂ) * Q.L.chart.root n := by
      exact_mod_cast StageNormalization.root_mul Q m n
    rw [div_mul_div_comm, ← h, mul_comm (Q.L.chart.root 1 : ℂ),
      mul_div_mul_right _ _ (root_ne Q 1)]

private theorem ratio_open : IsOpen ((ratio Q).ker : Set N₀) := by
  have he : ((ratio Q).ker : Set N₀) =
      Q.L.chart.root ⁻¹' {r | (Q.L.chart.root 1 : ℂ) / r = 1} := by
    ext m
    exact ⟨fun h => congrArg Units.val (show ratio Q m = 1 from h), fun h => Units.ext h⟩
  rw [he]
  exact Q.L.chart.smooth _

private theorem root_auto (m : N₀) : Q.L.chart.root (β₀ m) = Q.L.chart.root m := by
  let : SecondCountableTopology Q.L.chart.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  have hc : (rationalTwist N.α).conj m m = β₀ m := by
    change m⁻¹ * m * β₀ m = _
    rw [inv_mul_cancel, one_mul]
  rw [← hc]
  obtain ⟨e, he⟩ := Q.L.chart.exists_adU_intertwiner m m
  have heq := (Q.L.chart.modulus ((rationalTwist N.α).conj m m)).symm.trans
    (ParabolicChart.conjugate_scale Q.L.chart.du e (Q.L.chart.adU m).continuous
      (Q.L.chart.adU _).continuous he (Q.L.chart.modulus m))
  apply (sq_eq_sq₀ zero_le zero_le).mp
  apply ParabolicChart.scale_unique Q.L.chart.du
  simpa only [ENNReal.coe_pow] using heq

private theorem originLevi (m : N₀) : Q.L.chart.i (β₀ m) * Q.L.z =
    Q.L.z * α₀ (Q.L.chart.i m) := by
  have h := Q.L.chart.right 1 m
  change Q.L.chart.j (1 * β₀ m) = Q.L.chart.j 1 * α₀ (Q.L.chart.i m) at h
  rw [one_mul, Q.L.origin, Q.L.origin, map_one, one_mul] at h
  exact h

/-- The normalization and the operator at the new origin on the actual quotient. -/
theorem sourceJacquetAction : SourceJacquetAction.{u} := by
  intro F _ _ _ _ _ M N Q π hπ A hA
  let U := Q.L.chart.U
  let q := Jacquet.mk π.representation U
  obtain ⟨σ, hσ, hl, hs⟩ := unnormalized Q π hπ
  let T := (Q.L.chart.root 1 : ℂ)⁻¹ • (q.comp ((π.representation Q.L.z).comp A))
  have hT : ∀ a : U, T ∘ₗ π.representation a.val = T := by
    intro a
    apply LinearMap.ext
    intro v
    have ha := hA a.val v
    have hω : M.D.ω a.val = 1 := Q.measures.radical a.property
    rw [hω, Units.val_one, one_smul] at ha
    change (Q.L.chart.root 1 : ℂ)⁻¹ • q (π.representation Q.L.z (A (π.representation a.val v))) =
      (Q.L.chart.root 1 : ℂ)⁻¹ • q (π.representation Q.L.z (A v))
    rw [← ha, ← Module.End.mul_apply, ← map_mul, TemperedInduction.originU Q, map_mul, Module.End.mul_apply]
    exact congrArg ((Q.L.chart.root 1 : ℂ)⁻¹ • ·)
      (Jacquet.mk_apply_subgroup π.representation U (Q.L.chart.adU 1 a) _)
  let B := Jacquet.lift π.representation U T hT
  let τ := Langlands.twist (ratio Q) σ
  have hτ (m : rationalPoints N.G) (v : π) : τ m (q v) =
      ((Q.L.chart.root 1 : ℂ) / Q.L.chart.root m) • q (π.representation (Q.L.chart.i m) v) := by
    exact congrArg (((Q.L.chart.root 1 : ℂ) / Q.L.chart.root m) • ·) (hs m v)
  have hB (v : π) : B (q v) = (Q.L.chart.root 1 : ℂ)⁻¹ • q (π.representation Q.L.z (A v)) := rfl
  refine ⟨τ, B, (isAdmissible_twist_iff (ratio Q) σ (ratio_open Q)).mpr hσ,
    (finiteLength_twist_iff (ratio Q) σ).mpr hl, hτ, hB, ?_⟩
  intro m w
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective π.representation U w
  change τ (rationalPoints.mapEquiv N.α m) (B (q v)) = (N.D.ω m : ℂ) • B (τ m (q v))
  rw [hB, map_smul, hτ, root_auto, ← Module.End.mul_apply, ← map_mul, originLevi, map_mul,
    Module.End.mul_apply, hA, map_smul, map_smul, hτ, map_smul, hB]
  have hω : N.D.ω m = M.D.ω (Q.L.chart.i m) := by rw [Q.measures.character]; rfl
  rw [hω]
  simp only [smul_smul]
  congr 1
  ring

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
