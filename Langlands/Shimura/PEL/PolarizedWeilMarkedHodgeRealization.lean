import Langlands.AbelianScheme.ArtinianMarkedHodgeAction
import Langlands.AbelianScheme.ArtinianMarkedHodgeClassification
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianMarkedPolarizationCriterion
import Langlands.AlgebraicGeometry.Picard.RosatiBaseChangeReflection
import Langlands.Shimura.PEL.HarrisTaylorCMDvrGenericTransport

/-! # Realization of a polarized invariant Hodge step on a marked lift -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2600000

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

variable {P : Prerequisites.{0}} {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  (hm : IsLocalRing.maximalIdeal R * I = ⊥)
  {D : Type} [Ring D] [Algebra ℚ D] [StarRing D]
  {A : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{0} A.X.left) [Finite U.I₀]

local notation "S" => Spec (CommRingCat.of R)
local notation "S₀" => Spec (CommRingCat.of (R ⧸ I))
local notation "q" => quotientBaseMap I
local notation "A₀" => quotientBaseChange I A
local notation "PObj" base => PolarizedAction P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality base D

variable (Y : PolarizedAction P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    (Spec (CommRingCat.of (R ⧸ I))) D)
  (W : DualWitness (quotientBaseChange I A))
  (j : quotientBaseChange I A ≅ Y.actionObj.abelianScheme)

set_option quotPrecheck false in
local notation "Yref" => transportDvrGenericPolarizedAction P Y A₀ W j

/-- Invariant, self-annihilating lifts of the reference Hodge step. -/
def PolarizedHodgeSteps (B : H1 A.X.hom U →ₗ[R] H1 A.X.hom U →ₗ[R] R) : Type :=
  { M : LiftedHodgeSummands (I := I) U //
    (∀ y, y ∈ M.1 ↔ ∀ x ∈ M.1, B x y = 0) ∧
    ∀ a : D, ∀ x ∈ M.1, deRhamRationalPullback (A := A) (B := A) hI U U
      ((Yref).actionObj.action a).asHom x ∈ M.1 }

variable {dual : ArtinianPoincareDualFamily (R := R) P} (t : ArtinianPoincareTensorFamily P dual)
  (ht : t.Perfect I) (hHodge : t.HodgeCompatible I) (hSwap : t.PolarizationSwap I hI)
  (hMark : t.MarkingCompatible I hI)

set_option quotPrecheck false in
local notation "pairing" =>
  (t.polarizationPairing hI ht U W (Yref).polarization (Yref).isPolarization).toLinearMap

include hm hHodge hSwap hMark in
/-- The polarization and rational action lift on the same integral realization
of an invariant self-annihilating Hodge step. -/
theorem exists_polarizedLift_of_hodgeStep (M : PolarizedHodgeSteps (P := P) hI U Y W j pairing) :
    ∃ (X : PObj S) (m : quotientBaseChange I X.actionObj.abelianScheme ≅ A₀)
      (V : Scheme.AffineOpenCover.{0} X.actionObj.abelianScheme.X.left) (hV : Finite V.I₀),
      let := hV
      markedHodgeF1 hI V U ((rationalization S₀).mapIso m) = M.1.1 ∧
      (∀ a : D, comp0 _ _ _
        (rationalBaseChangeHom q (X.actionObj.action a).asHom) (homToHom0 m.hom) =
        comp0 _ _ _ (homToHom0 m.hom) ((Yref).actionObj.action a).asHom) ∧
      let WX := X.dualWitness P
      let WX₀ := WX.pullback P q
      WX.pullbackMap P q WX₀ X.polarization =
        WX₀.transportMap P m W (Yref).polarization := by
  let Y₀ := Yref
  let ρ := Y₀.actionObj.action
  obtain ⟨B, m, V, hV, hM⟩ := exists_markedHodgeLift hI U hm M.1
  let := hV
  let e := (rationalization S₀).mapIso m
  have hStep : markedHodgeF1 hI V U e = M.1.1 := hM
  have hIntegral :
      (hodgeF1 B.X.hom V).comap (deRhamPullbackH1 hI V U m.hom) = M.1.1 := by
    rw [← hStep, markedHodgeF1, show e.hom = homToHom0 m.hom from rfl, deRhamRationalPullback_ofHom]
  obtain ⟨WB, lam, hlam⟩ := exists_markedPolarizationLift_of_poincareTensor
    hI t ht hHodge hSwap hMark U W Y₀.polarization Y₀.isPolarization B m V (by
      change ∀ y, y ∈ (hodgeF1 B.X.hom V).comap (deRhamPullbackH1 hI V U m.hom) ↔ _
      rw [hIntegral]
      exact M.2.1)
  let WB₀ := WB.pullback P q
  let Z := transportDvrGenericPolarizedAction P Y₀ (quotientBaseChange I B) WB₀ m
  let eZ := transportDvrGenericActionIso P Y₀ (quotientBaseChange I B) WB₀ m
  have hIntertwine (a : D) : comp0 _ _ _ (Z.actionObj.action a).asHom e.hom =
      comp0 _ _ _ e.hom (ρ a).asHom := RationalAlgebraAction.intertwines eZ.hom a
  obtain ⟨σ, hσ⟩ := exists_rationalAction_of_markedHodgeStable hI U V e
    ρ Z.actionObj.action hIntertwine (fun a => by
      unfold markedHodgeF1Stable
      rw [hStep]
      exact M.2.2 a)
  have hsq : RingHom.ker (Ideal.Quotient.mk I) * RingHom.ker (Ideal.Quotient.mk I) = ⊥ := by
    simpa only [Ideal.mk_ker] using hI
  let := specMap_surjective_of_squareZero_ker (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hsq
  have hpol₀ : WB₀.IsPolarization P (WB.pullbackMap P q WB₀ lam) := by
    rw [hlam]
    exact WB₀.isPolarization_transportMap P m W Y₀.polarization Y₀.isPolarization
  have hpol : WB.IsPolarization P lam :=
    WB.isPolarization_of_squareZero_reduction P (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective hsq WB₀ lam hpol₀
  let add := relativeDualSchemeMapAdditivity P.preservation P.stability S B B WB.hasDual WB.hasDual
  let add₀ := relativeDualSchemeMapAdditivity P.preservation P.stability S₀ _ _ WB₀.hasDual WB₀.hasDual
  have hcompat : IsInvolutionCompatible P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability WB.hasDual add WB.inverseBundle
      WB.evaluation WB.geometry σ.toRingHom (homToHom0 lam) := by
    apply IsInvolutionCompatible.of_surjective_baseChange P q WB WB₀ add add₀
    change IsInvolutionCompatible P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability WB₀.hasDual add₀ WB₀.inverseBundle
      WB₀.evaluation WB₀.geometry ((rationalBaseChangeEnd q B).comp σ).toRingHom
      (rationalDualBaseChangeHom P.preservation P.stability P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.universality P.compatibility q B
        WB.hasDual WB.geometry WB.inverseBundle WB.evaluation WB₀.hasDual WB₀.geometry
        WB₀.inverseBundle WB₀.evaluation (homToHom0 lam))
    rw [rationalDualBaseChangeHom_homToHom0, hσ]
    have hlamZ : dualAbelianBaseChangeMap P.preservation P.stability P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.universality P.compatibility q B
        WB.hasDual WB.geometry WB.inverseBundle WB.evaluation WB₀.hasDual WB₀.geometry
        WB₀.inverseBundle WB₀.evaluation lam = Z.polarization := hlam
    rw [hlamZ]
    exact Z.involutionCompatible
  let X : PObj S :=
    { actionObj := RationalAlgebraAction.of B σ
      hasDual := WB.hasDual
      geometry := WB.geometry
      inversePoincare := WB.inverseBundle
      evaluation := WB.evaluation
      dualEndAdditivity := add
      polarization := lam
      isPolarization := hpol
      faithful := by
        intro a b hab
        apply Z.faithful
        have heq : (rationalBaseChangeEnd q B).comp σ a = (rationalBaseChangeEnd q B).comp σ b :=
          congrArg (rationalBaseChangeEnd q B) hab
        rw [hσ] at heq
        exact heq
      involutionCompatible := hcompat }
  refine ⟨X, m, V, hV, hM, ?_, hlam⟩
  intro a
  have hcut : ((rationalBaseChangeEnd q B).comp σ a).asHom = (Z.actionObj.action a).asHom :=
    congrArg (fun θ : D →ₐ[ℚ] End0 (quotientBaseChange I B) => (θ a).asHom) hσ
  change comp0 _ _ _ (((rationalBaseChangeEnd q B).comp σ a).asHom) e.hom =
    comp0 _ _ _ e.hom (ρ a).asHom
  rw [hcut]
  exact hIntertwine a

end Langlands.Shimura.PEL.PolarizedWeilLevel
