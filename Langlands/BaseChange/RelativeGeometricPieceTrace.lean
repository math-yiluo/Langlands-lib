import Langlands.BaseChange.RelativeGeometricPieceOperator
import Langlands.BaseChange.TwistedCharacter.InductionTwist

/-! # Reading the normalized geometric traces as relative inductions -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v z

section Normalization

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (K : BlockShape n) (R : BlockRefinement K)
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (ω : Representation ℂ (refinedLevi D.Carrier K R) V)

local notation "E" => D.Carrier
local notation "C" => K.flatten R
local notation "P" => relParabolic E K C
local notation "Q" => refinedParabolic E K R
local notation "pr" => relProjection E K C
local notation "χ" => relativeLeviHalfModulus T K R
local notation "Ω" => refinedInducingRepresentation K R (T.refinedLeviHalfModulus K R) ω
set_option quotPrecheck false in
local notation "ωf" => ω.comp (flattenedLeviEquiv E K R).toMonoidHom
local notation "ξ" => twist χ ωf

/-- The normalized induction is relative smooth induction of the flattened
coefficient twisted by the relative half modulus. -/
private def geometricPieceRelativeEquiv :
    letI := T.topology
    letI := T.leviTopologicalGroup K
    Representation.Equiv (smoothInduced P ((ξ).comp pr)) (T.normalizedRefinedInduced K R ω) := by
  letI := T.topology
  letI := T.leviTopologicalGroup K
  let he := relParabolic_eq_refinedParabolic E K R
  let e := MulEquiv.subgroupCongr he
  let c : Representation.Equiv ((ξ).comp pr) ((Ω).comp e.toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ V) (fun q => by
      apply LinearMap.ext
      intro x
      change
        (T.refinedLeviHalfModulus K R (flattenedLeviEquiv E K R (pr q)) : ℂ) •
          ω (flattenedLeviEquiv E K R (pr q)) x =
        (T.refinedLeviHalfModulus K R (refinedLeviProjection E K R (e q)) : ℂ) •
          ω (refinedLeviProjection E K R (e q)) x
      rw [relProjection_flattenedLeviEquiv])
  exact (smoothInducedEquiv P c).trans (smoothInducedSubgroupCongr P Q he Ω)

private theorem geometricPieceRelativeEquiv_eval :
    letI := T.topology
    letI := T.leviTopologicalGroup K
    ∀ (f : SmoothFunctions P ((ξ).comp pr)) (m : K.Levi E),
      eval Q Ω (geometricPieceRelativeEquiv T K R ω f) m = eval P ((ξ).comp pr) f m := by
  let := T.topology
  let := T.leviTopologicalGroup K
  intro f m
  unfold geometricPieceRelativeEquiv
  rw [Representation.Equiv.trans_apply]
  refine (smoothInducedSubgroupCongr_eval P Q (relParabolic_eq_refinedParabolic E K R)
    Ω _ m).trans ?_
  rfl

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]

/-- A piece operator with the geometric evaluation law gives the canonical
relative induced twisted trace. -/
theorem geometricPieceTwistedTrace_eq_relative :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup K
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∀ [TotallyDisconnectedSpace (K.Levi E)] [MeasurableSpace (K.Levi E)]
      [BorelSpace (K.Levi E)] (μ : Measure (K.Levi E))
      [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
      [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (a : Representation.Equiv (ωf) ((ωf).comp (leviAut σ C).toMonoidHom))
      (hP : IsAdmissible (T.normalizedRefinedInduced K R ω))
      (d : Module.End ℂ (SmoothFunctions Q Ω)),
      (∀ (f : SmoothFunctions Q Ω) (m : K.Levi E),
        eval Q Ω (d f) (leviAut σ K m) = a (eval Q Ω f m)) →
      ∃ hI : IsAdmissible (smoothInduced P ((ξ).comp pr)),
        twistedDistribution μ _ hP d =
          twistedDistribution μ _ hI
            (relInducedSigmaIntertwiner σ K C (ξ)
              (twistTwistedIntertwiner (leviAut σ C) χ
                (relativeLeviHalfModulus_entrywise T K R σ) a)).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup K
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  intro _ _ _ μ _ _ _ σ a hP d hd
  let e := geometricPieceRelativeEquiv T K R ω
  let c := twistTwistedIntertwiner (leviAut σ C) χ (relativeLeviHalfModulus_entrywise T K R σ) a
  let A := relInducedSigmaIntertwiner σ K C (ξ) c
  have hI := isAdmissible_of_equiv e.symm hP
  refine ⟨hI, (twistedDistribution_eq_of_equivariant μ _ hI _ hP A.toLinearMap d
    e.toLinearEquiv (fun m f => e.toIntertwiningMap.isIntertwining _ _ m f) ?_).symm⟩
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext m
  obtain ⟨x, rfl⟩ := (leviAut σ K).surjective m
  change eval Q Ω (e (A f)) (leviAut σ K x) = eval Q Ω (d (e f)) (leviAut σ K x)
  rw [geometricPieceRelativeEquiv_eval, hd, geometricPieceRelativeEquiv_eval]
  rw [show A = relInducedSigmaIntertwiner σ K C (ξ) c from rfl, eval_relInducedSigmaIntertwiner,
    MulEquiv.symm_apply_apply]
  rfl

end Normalization

section Character

variable {E : Type v} [Field E] {n : ℕ} {K C : BlockShape n}

/-- Restrict an ambient character along the relative diagonal section. -/
def relativeCharacterRestriction (h : C.parabolic E ≤ K.parabolic E)
    (ψ : K.Levi E →* ℂˣ) : C.Levi E →* ℂˣ :=
  ψ.comp ((relParabolic E K C).subtype.comp (relLeviSection h))

private theorem relativeCharacterRestriction_projection (h : C.parabolic E ≤ K.parabolic E)
    (ψ : K.Levi E →* ℂˣ)
    (hker : (relProjection E K C).ker ≤ (ψ.comp (relParabolic E K C).subtype).ker)
    (q : relParabolic E K C) :
    ψ q.val = relativeCharacterRestriction h ψ (relProjection E K C q) := by
  let s := relLeviSection h (relProjection E K C q)
  have hk : q * s⁻¹ ∈ (relProjection E K C).ker := by
    change relProjection E K C (q * s⁻¹) = 1
    rw [map_mul, map_inv, relProjection_section h, mul_inv_cancel]
  have hp := hker hk
  change ψ (q.val * s.val⁻¹) = 1 at hp
  rw [map_mul, map_inv] at hp
  exact mul_inv_eq_one.mp hp

variable {F : Type u} [Field F] [TopologicalSpace F]
  [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E] [IsModuleTopology F E]
  [MeasurableSpace (K.Levi E)] [BorelSpace (K.Levi E)] [T2Space (K.Levi E)]
  [LocallyCompactSpace (K.Levi E)] [TotallyDisconnectedSpace (K.Levi E)]
  (μ : Measure (K.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- Move a σ-invariant ambient character through relative induction when
it is trivial on the kernel of the relative Levi projection. -/
theorem characterTwistDistribution_relInduced (σ : E ≃ₐ[F] E)
    (h : C.parabolic E ≤ K.parabolic E)
    (ψ : K.Levi E →* ℂˣ) (hψ : IsOpen (ψ.ker : Set (K.Levi E)))
    (hσ : ∀ m, ψ (leviAut σ K m) = ψ m)
    (hker : (relProjection E K C).ker ≤ (ψ.comp (relParabolic E K C).subtype).ker)
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    (ξ : Representation ℂ (C.Levi E) V)
    (a : ξ.Equiv (ξ.comp (leviAut σ C).toMonoidHom))
    (hI : IsAdmissible (smoothInduced (relParabolic E K C) (ξ.comp (relProjection E K C)))) :
    let η := relativeCharacterRestriction h ψ
    ∃ (hησ : ∀ m, η (leviAut σ C m) = η m)
      (hI' : IsAdmissible (smoothInduced (relParabolic E K C)
        ((twist η ξ).comp (relProjection E K C)))),
      characterTwistDistribution ψ hψ
        (twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ K C ξ a).toLinearMap) =
      twistedDistribution μ _ hI' (relInducedSigmaIntertwiner σ K C (twist η ξ)
        (twistTwistedIntertwiner (leviAut σ C) η hησ a)).toLinearMap := by
  let η := relativeCharacterRestriction h ψ
  have hη := relativeCharacterRestriction_projection h ψ hker
  have hησ (m : C.Levi E) : η (leviAut σ C m) = η m := by
    let q := relLeviSection h m
    let q' : relParabolic E K C := ⟨leviAut σ K q, (leviAut_mem_relParabolic_iff σ K C q).2 q.2⟩
    have hp := hη q'
    rw [show relProjection E K C q' = leviAut σ C m by
      rw [relProjection_leviAut, relProjection_section h]] at hp
    exact hp.symm.trans (hσ q)
  obtain ⟨hI', he⟩ := characterTwistDistribution_induced μ (leviAut σ K)
    (continuous_leviAut σ K) (continuous_leviAut_symm σ K) _ (leviAut_mem_relParabolic_iff σ K C)
    (relProjection E K C) (leviAut σ C) (relProjection_leviAut σ K C) ξ a
    ψ hψ hσ η hησ hη hI
  exact ⟨hησ, hI', he⟩

end Character

end Langlands.BaseChange.TwistedLeviPaleyWiener
