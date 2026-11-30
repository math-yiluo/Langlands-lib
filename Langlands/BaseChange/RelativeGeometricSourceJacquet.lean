import Langlands.BaseChange.RelativeGeometricSourceCoefficient
import Langlands.Representation.Jacquet.CharacterTwistEquiv

/-! # The unnormalized Jacquet coefficients of the geometric source terms -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory
open NestedInductionProof (leviCast)

universe u v z

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (Q : BlockRefinement B) (L : BlockRefinement (B.flatten Q))
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (Ξ : Representation ℂ ((B.flatten Q).Levi D.Carrier) V)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
set_option quotPrecheck false in
local notation "C" => (B.flatten Q).flatten L
local notation "U" => B.composeRefinement Q L
local notation "M" => B.flatten U
set_option quotPrecheck false in
local notation "hMC" => (B.flatten_composeRefinement Q L).symm
local notation "χQ" => relativeLeviHalfModulus T B Q
local notation "χU" => relativeLeviHalfModulus T B U
local notation "ρ" => twist (χQ)⁻¹ Ξ
local notation "ξ" => twist χU (geometricSourceCoefficient T B Q L ρ)
local notation "Ind[" X "," Y "]" τ =>
  smoothInduced (relParabolic E X Y) (MonoidHom.comp τ (relProjection E X Y))

private theorem refinedUnipotent_le_ker_inv_half :
    refinedUnipotent E H L ≤ ((χQ)⁻¹).ker := by
  intro m hm
  have h := refinedUnipotent_le_ker_relativeLeviHalfModulus T B Q L hm
  change χQ m = 1 at h
  change (χQ m)⁻¹ = 1
  rw [h, inv_one]

private def geometricSourceQuotientEquiv :
    RefinedJacquetModule H L ρ ≃ₗ[ℂ] RelJacquetModule C Ξ :=
  (Jacquet.twistCoinvariantsLinearEquiv (χQ)⁻¹ Ξ (refinedUnipotent E H L)
    (refinedUnipotent_le_ker_inv_half T B Q L)).trans
    (relativeJacquetQuotientEquiv L Ξ).symm

private theorem geometricSourceQuotientEquiv_mk (x : V) :
    geometricSourceQuotientEquiv T B Q L Ξ (refinedJacquetMk H L ρ x) =
      relJacquetMk C Ξ x := by
  change (relativeJacquetQuotientEquiv L Ξ).symm (refinedJacquetMk H L Ξ x) = _
  exact (relativeJacquetQuotientEquiv L Ξ).symm_apply_eq.mpr
    (relativeJacquetQuotientEquiv_mk L Ξ x).symm

private theorem leviCast_symm_eq {X Y : BlockShape n} (h : X = Y) :
    (leviCast E h).symm = leviCast E h.symm := by
  subst Y
  rfl

variable (hC : ((B.flatten Q).flatten L).parabolic D.Carrier ≤
  (B.flatten Q).parabolic D.Carrier)

/-- The half-modulus twist of the geometric source coefficient identifies
with the unnormalized relative Jacquet quotient of the original coefficient. -/
def geometricSourceRelJacquetEquiv :
    Representation.Equiv ξ
      ((relJacquet (B := H) («C» := C) hC Ξ).comp (leviCast E (hMC)).toMonoidHom) := by
  refine Representation.Equiv.mk (geometricSourceQuotientEquiv T B Q L Ξ) ?_
  intro m
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective ρ (refinedUnipotent E H L) y
  let e := geometricSourceQuotientEquiv T B Q L Ξ
  let q := leviCast E (hMC) m
  let r := flattenedLeviEquiv E H L q
  let χL := relativeLeviHalfModulus T H L
  have hq : (leviCast E (B.flatten_composeRefinement Q L)).symm m = q := by
    rw [leviCast_symm_eq]
  change e ((χU m : ℂ) • T.normalizedRefinedJacquet H L ρ
    (flattenedLeviEquiv E H L ((leviCast E (B.flatten_composeRefinement Q L)).symm m))
      (refinedJacquetMk H L ρ x)) =
    relJacquet hC Ξ q (e (refinedJacquetMk H L ρ x))
  rw [hq]
  change e ((χU m : ℂ) • T.normalizedRefinedJacquet H L ρ r (refinedJacquetMk H L ρ x)) =
    relJacquet hC Ξ q (e (refinedJacquetMk H L ρ x))
  have hδ := DFunLike.congr_fun (relativeLeviHalfModulus_stages T B Q L hC) q
  change χU (leviCast E (B.flatten_composeRefinement Q L) q) =
    χQ (relLeviSection hC q).val * χL q at hδ
  have hm : leviCast E (B.flatten_composeRefinement Q L) q = m := by
    rw [← hq, MulEquiv.apply_symm_apply]
  rw [hm, relLeviSection_val_flatten E H L] at hδ
  have hr := (Parabolic.FirstAdjointness.refinedJacquetMk_levi T H L ρ r x).symm
  change (χL q : ℂ) • T.normalizedRefinedJacquet H L ρ r (refinedJacquetMk H L ρ x) =
    refinedJacquetMk H L ρ (ρ r.val x) at hr
  rw [hδ, Units.val_mul, mul_smul, hr, map_smul]
  change (χQ r.val : ℂ) • geometricSourceQuotientEquiv T B Q L Ξ
    (refinedJacquetMk H L ρ (ρ r.val x)) =
    relJacquet hC Ξ q (geometricSourceQuotientEquiv T B Q L Ξ (refinedJacquetMk H L ρ x))
  rw [geometricSourceQuotientEquiv_mk, geometricSourceQuotientEquiv_mk, relJacquet_mk,
    relLeviSection_val_flatten E H L]
  change (χQ r.val : ℂ) • relJacquetMk C Ξ (((χQ r.val)⁻¹ : ℂˣ) • Ξ r.val x) =
    relJacquetMk C Ξ (Ξ r.val x)
  rw [Units.smul_def, map_smul, ← mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_smul]

/-- The source coefficient comparison sends each class to the class of the
same vector in the relative Jacquet quotient. -/
theorem geometricSourceRelJacquetEquiv_mk (x : V) :
    geometricSourceRelJacquetEquiv T B Q L Ξ hC (refinedJacquetMk H L ρ x) =
      relJacquetMk C Ξ x :=
  geometricSourceQuotientEquiv_mk T B Q L Ξ x

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]

/-- A geometric source term is the twisted trace of unnormalized induction
of the unnormalized relative Jacquet quotient from the original coefficient. -/
theorem twistedDistribution_geometricSource_eq_relJacquet :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    ∀ [TotallyDisconnectedSpace (B.Levi E)] [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
      (μ : Measure (B.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
      [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (a : Ξ.Equiv (Ξ.comp (leviAut σ H).toMonoidHom)),
    let c := twistTwistedIntertwiner (leviAut σ H) (χQ)⁻¹
      (fun m => congrArg Inv.inv (relativeLeviHalfModulus_entrywise T B Q σ m)) a
    let d := twistTwistedIntertwiner (leviAut σ M) χU
      (relativeLeviHalfModulus_entrywise T B U σ) (geometricSourceSigmaEquiv T B Q L ρ σ c)
    ∀ hI : IsAdmissible (Ind[B,M] ξ),
      ∃ hJ : IsAdmissible (Ind[B,C] (relJacquet hC Ξ)),
        twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B M ξ d).toLinearMap =
          twistedDistribution μ _ hJ
            (relInducedSigmaIntertwiner σ B C (relJacquet hC Ξ)
              (relJacquetSigmaIntertwiner σ hC a)).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space B
  let := T.leviLocallyCompactSpace B
  intro _ _ _ μ _ _ _ σ a c d hI
  let e := geometricSourceRelJacquetEquiv T B Q L Ξ hC
  have he (y : RefinedJacquetModule H L ρ) :
      e (d y) = relJacquetSigmaIntertwiner σ hC a (e y) := by
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective ρ (refinedUnipotent E H L) y
    change e (geometricSourceSigmaEquiv T B Q L ρ σ c (refinedJacquetMk H L ρ x)) =
      relJacquetSigmaIntertwiner σ hC a (e (refinedJacquetMk H L ρ x))
    rw [geometricSourceSigmaEquiv_apply]
    change e (refinedJacquetMk H L ρ (a x)) =
      relJacquetSigmaIntertwiner σ hC a (e (refinedJacquetMk H L ρ x))
    simp only [e, geometricSourceRelJacquetEquiv_mk, relJacquetSigmaIntertwiner_mk]
  exact twistedDistribution_relInduced_congr μ σ (hMC) ξ (relJacquet hC Ξ)
    d (relJacquetSigmaIntertwiner σ hC a) e he hI

end Langlands.BaseChange.TwistedLeviPaleyWiener
