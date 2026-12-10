import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.CentralCoverAutomorphicLeviRestriction
import Langlands.Covering.CentralCoverCuspidalNormOneSeparation
import Langlands.Covering.CentralCoverFiniteLeviRestrictions
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction

/-! # Separation by cuspidal pairings for a covering parabolic -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator adelicDifferentialCommutator_of_smooth)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (fam : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts fam π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "q[" J "]" => (fam.l J ≫ fam.p J)
local notation "j[" J "]" => ContinuousMonoidHom.toMonoidHom
  (AdelicGroupPoints.map F (fam.M J) G q[J])
local notation "EM[" J "]" => CoverPullback π j[J]
local notation "πM[" J "]" => coverPullbackProjection π j[J]
local notation "σM[" J "]" => coverPullbackRationalLift q[J] hσ
local notation "C[" J "]" => adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)
local notation "fiber[" J "]" => coverPullbackRestriction (π := π) q[J]

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.affineU
  StandardParabolicFamily.finiteTypeM StandardParabolicFamily.isClosedImmersion_p

/-- Every translated Levi fibre pairs to zero with every intrinsic cuspidal
automorphic test on the norm-one quotient of that covering Levi. -/
def InCoverCuspidalAnnihilator (J : Idx) (f : E → ℂ) : Prop :=
  have := ‹IsTopologicalGroup E›
  ∀ (H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J))), CompactIwasawa.IsMaximalCompact H →
    ∀ ψ : EM[J] → ℂ,
      IsCoverAutomorphicFunctionOn (fam.leviSmooth J) C[J] πM[J] σM[J].range H (rho.restrict q[J]) ψ →
      IsCoverCuspidal πM[J] σM[J] ψ →
      ∀ t : E, (∫ x, coverNormOnePairingIntegrand (isRationalLift_coverPullback q[J] hσ)
          (fiber[J] t f) ψ 1 x
        ∂coverNormOneQuotientMeasure (coverPullback q[J] hπ) (isRationalLift_coverPullback q[J] hσ)) = 0

/-- The cuspidal norm-one tests separate relatively cuspidal automorphic
functions on a standard covering parabolic. -/
def CoverParabolicCuspidalSeparationStatement : Prop :=
  have := hN
  ∀ (J : Idx) (jU : parabolicUnipotentImage F (fam.p J) (fam.iU J) →* E),
    IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p J) K →
      ∀ f : E → ℂ,
        IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU J) (fam.l J) jU)
          (K.comap (ofInfinite F G).toMonoidHom) rho f →
        lifts.IsCuspidalAlong J f → InCoverCuspidalAnnihilator hπ hσ fam rho J f → f = 0

set_option maxHeartbeats 650000 in
theorem coverParabolicCuspidalSeparation :
    CoverParabolicCuspidalSeparationStatement hπ hσ fam lifts rho hN hsmooth hcalc := by
  intro J jU hjU K hK hKIw f hf hCusp hTests
  let M := fam.M J
  let p := fam.p J
  let iU := fam.iU J
  let l := fam.l J
  let q := q[J]
  let : IsAffineHom M.X.hom := isAffineHom_of_isAffine _
  let hG := fam.connectedReductive
  let hP := (fam.isCompatible J).parabolic
  let hLevi := (fam.isCompatible J).levi
  let hU := fam.isUnipotentRadical J
  let hmul := hLevi.isIso_subgroupMultiplication_of_radical hU
  let hπM := coverPullback q hπ
  let hσM := isRationalLift_coverPullback q hσ
  let aM := coverPullbackToAmbient π j[J]
  obtain ⟨H, hH, hRestrict⟩ :=
    coverAutomorphicLeviRestriction hπ hσ iU l jU hsmooth (fam.leviSmooth J) hcalc C[J] rho
      hG hP hU hLevi hmul hjU hN K hK
  obtain ⟨L, hL, hFix⟩ := hf.2.1.2.2
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  obtain ⟨W, hW, _, _, hProfiles⟩ :=
    exists_finite_coverCompactProfiles Kinf ⟨f, hf.2.1.1⟩ hf.2.2.1
  obtain ⟨T, hT, hDetect⟩ :=
    coverFiniteLeviRestrictions hπ iU l jU hjU.lift hmul K hK hKIw L hL W hW
  refine hDetect f (fun x hx => hf.1 x (Subgroup.mem_sup_left hx)) hFix hProfiles (fun t ht => ?_)
  let g := fiber[J] t f
  have hg := hRestrict t (hT t ht) f hf
  have hc := coverLeviFibreCuspidality fam hπ hσ lifts J jU hjU f hf.2.1.1 hf.1 hCusp t
  refine coverCuspidalNormOneSeparation hπM hσM (rho.restrict q) hN (fam.leviSmooth J) C[J]
    hLevi.isConnectedReductive H hH g hg hc (fun ψ hψ hcψ b => ?_)
  have h := hTests H hH ψ hψ hcψ (aM b * t)
  have he : coverNormOnePairingIntegrand hσM g ψ b =
      coverNormOnePairingIntegrand hσM (fiber[J] (aM b * t) f) ψ 1 := by
    funext x
    simp only [coverNormOnePairingIntegrand, coverNormOneRationalRestriction, mul_one]
    change f (aM ((Quotient.out x : coverNormOneSubgroup πM[J]).val * b) * t) * _ =
      f (aM (Quotient.out x : coverNormOneSubgroup πM[J]).val * (aM b * t)) * _
    rw [map_mul, mul_assoc]
  change (∫ x, coverNormOnePairingIntegrand hσM g ψ b x ∂coverNormOneQuotientMeasure hπM hσM) = 0
  rw [he]
  exact h

end Langlands.Covering.CentralCover
