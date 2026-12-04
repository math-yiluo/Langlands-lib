import Langlands.Shimura.PEL.PolarizedWeilMarkedReduction
import Langlands.Shimura.PEL.PolarizedWeilMarkedHodgeRealization
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianRationalPolarizationCriterion

/-! # Hodge steps of residue-marked polarized lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

/- The quotient ring written with the instance path of `Ideal.Quotient.mk`, so that
its spectrum is syntactically the source of `quotientBaseMap`. -/
local notation "Rq[" R "," I "]" => @HasQuotient.Quotient R (@Ideal R (@Ring.toSemiring R CommRing.toRing))
  (@Ideal.instHasQuotient R CommRing.toRing) I

variable (P : Prerequisites.{0}) {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  (hm : IsLocalRing.maximalIdeal R * I = ⊥)
  {D : Type} [Ring D] [Algebra ℚ D] [StarRing D]
  {T : Scheme.{0}} [QuasiSeparatedSpace T]
  (b : T ⟶ Spec (CommRingCat.of R)) (i : Spec (CommRingCat.of Rq[R, I]) ≅ T)
  (hq : i.hom ≫ b = quotientBaseMap I)
  (Y : PolarizedAction P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality T D)
  {A : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{0} A.X.left) [Finite U.I₀]
  (W : DualWitness (quotientBaseChange I A))
  (j : quotientBaseChange I A ≅ (baseChange i.hom).obj Y.actionObj.abelianScheme)
  {dual : ArtinianPoincareDualFamily (R := R) P} (t : ArtinianPoincareTensorFamily P dual)
  (ht : t.Perfect I) (hHodge : t.HodgeCompatible I) (hSwap : t.PolarizationSwap I hI)
  (hMark : t.MarkingCompatible I hI)
  (naturality : DualAbelianBaseChangeNaturalityStatement.{0})

local notation "S" => Spec (CommRingCat.of R)
local notation "S₀" => Spec (CommRingCat.of Rq[R, I])
local notation "A₀" => quotientBaseChange I A
local notation "YQ" => polarizedPullbackSurjective P i.hom Y
local notation "Z" => transportDvrGenericPolarizedAction P YQ A₀ W j
local notation "mark[" X "]" => polarizedReferenceMarkEquiv P b i hq Y j X
local notation "pairing" =>
  (t.polarizationPairing hI ht U W (Z).polarization (Z).isPolarization).toLinearMap
local notation "PObj" base => PolarizedAction P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality base D

include hm hHodge hSwap hMark naturality in
/-- A residue marking of a polarized lift which is equivariant and a rational
similitude gives an invariant self-annihilating complemented Hodge step of the
reference. -/
def polarizedHodgeStepOfResidueMark (X : PObj S)
    (V : Scheme.AffineOpenCover.{0} X.actionObj.abelianScheme.X.left) [Finite V.I₀]
    (WV : DualWitness ((baseChange b).obj X.actionObj.abelianScheme))
    (e : Rationalization.of ((baseChange b).obj X.actionObj.abelianScheme) ≅
      Rationalization.of Y.actionObj.abelianScheme)
    (hr : ∃ r : ℚˣ, WV.rationalPullback P (Y.dualWitness P) e.hom (homToHom0 Y.polarization) =
      (r : ℚ) • homToHom0 ((X.dualWitness P).pullbackMap P b WV X.polarization))
    (hAct : ∀ a : D, comp0 _ _ _ (rationalBaseChangeHom b (X.actionObj.action a).asHom) e.hom =
      comp0 _ _ _ e.hom (Y.actionObj.action a).asHom) :
    PolarizedHodgeSteps (P := P) hI U YQ W j pairing :=
  ⟨markedHodgeLift hI V U (mark[X] e),
    Exists.elim hr fun r hr =>
      markedHodgeF1_selfOrthogonal_of_rationalSimilitude (A := A) (B := X.actionObj.abelianScheme)
        hI hm t ht hHodge hSwap hMark U V W (Z).polarization (Z).isPolarization
        (X.dualWitness P) X.polarization X.isPolarization naturality (mark[X] e) r
        ((polarizedReferenceMarkEquiv_multiple_iff P b i hq Y W j X naturality WV e r).mpr hr),
    fun a => markedHodgeF1Stable_of_liftedEndomorphism (A := A) (B := X.actionObj.abelianScheme)
      hI U V (mark[X] e) (a := ((Z).actionObj.action a).asHom) (X.actionObj.action a).asHom
      ((polarizedReferenceMarkEquiv_intertwines_iff P b i hq Y W j X e a).mpr (hAct a))⟩

include hm hHodge hSwap hMark naturality in
/-- The submodule of the Hodge step attached to a residue marking is the
transported Hodge step of the lift. -/
theorem polarizedHodgeStepOfResidueMark_val (X : PObj S)
    (V : Scheme.AffineOpenCover.{0} X.actionObj.abelianScheme.X.left) [Finite V.I₀]
    (WV : DualWitness ((baseChange b).obj X.actionObj.abelianScheme))
    (e : Rationalization.of ((baseChange b).obj X.actionObj.abelianScheme) ≅
      Rationalization.of Y.actionObj.abelianScheme)
    (hr : ∃ r : ℚˣ, WV.rationalPullback P (Y.dualWitness P) e.hom (homToHom0 Y.polarization) =
      (r : ℚ) • homToHom0 ((X.dualWitness P).pullbackMap P b WV X.polarization))
    (hAct : ∀ a : D, comp0 _ _ _ (rationalBaseChangeHom b (X.actionObj.action a).asHom) e.hom =
      comp0 _ _ _ e.hom (Y.actionObj.action a).asHom) :
    (polarizedHodgeStepOfResidueMark P hI hm b i hq Y U W j t ht hHodge hSwap hMark naturality
      X V WV e hr hAct).1.1 = markedHodgeF1 hI V U (mark[X] e) :=
  rfl

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [IsLocalRing (R ⧸ I)] in
include naturality in
/-- Conversely, a polarized lift whose reduction is integrally identified with
the reference, compatibly with actions and polarizations, comes from an
equivariant residue marking with multiplier one. -/
theorem exists_residueMark_of_polarizedLift (X : PObj S)
    (m : quotientBaseChange I X.actionObj.abelianScheme ≅ A₀)
    (hAct : ∀ a : D, comp0 _ _ _
      (rationalBaseChangeHom (quotientBaseMap I) (X.actionObj.action a).asHom) (homToHom0 m.hom) =
      comp0 _ _ _ (homToHom0 m.hom) ((Z).actionObj.action a).asHom)
    (hPol : let WX := X.dualWitness P
      let WX₀ := WX.pullback P (quotientBaseMap I)
      WX.pullbackMap P (quotientBaseMap I) WX₀ X.polarization =
        WX₀.transportMap P m W (Z).polarization)
    (WV : DualWitness ((baseChange b).obj X.actionObj.abelianScheme)) :
    ∃ g : Rationalization.of ((baseChange b).obj X.actionObj.abelianScheme) ≅
        Rationalization.of Y.actionObj.abelianScheme,
      mark[X] g = (rationalization S₀).mapIso m ∧
      (∀ a : D, comp0 _ _ _ (rationalBaseChangeHom b (X.actionObj.action a).asHom) g.hom =
        comp0 _ _ _ g.hom (Y.actionObj.action a).asHom) ∧
      WV.rationalPullback P (Y.dualWitness P) g.hom (homToHom0 Y.polarization) =
        ((1 : ℚˣ) : ℚ) • homToHom0 ((X.dualWitness P).pullbackMap P b WV X.polarization) := by
  let eQ := (rationalization S₀).mapIso m
  let g := (mark[X]).symm eQ
  have hg : mark[X] g = eQ := (mark[X]).apply_symm_apply eQ
  have hgh : (mark[X] g).hom = homToHom0 m.hom := congrArg Iso.hom hg
  refine ⟨g, hg, fun a => ?_, ?_⟩
  · apply (polarizedReferenceMarkEquiv_intertwines_iff P b i hq Y W j X g a).mp
    rw [hgh]
    exact hAct a
  · apply (polarizedReferenceMarkEquiv_multiple_iff P b i hq Y W j X naturality WV g _).mp
    rw [hgh, Units.val_one, one_smul, DualWitness.rationalPullback_ofHom]
    exact congrArg homToHom0 hPol.symm

include hm hHodge hSwap hMark naturality in
/-- Every invariant self-annihilating complemented Hodge step of the reference
is the transported Hodge step of a polarized lift with an equivariant residue
marking of multiplier one. -/
theorem exists_residueMark_of_polarizedHodgeStep
    (L : PolarizedHodgeSteps (P := P) hI U YQ W j pairing)
    (WV : ∀ X : PObj S, DualWitness ((baseChange b).obj X.actionObj.abelianScheme)) :
    ∃ (X : PObj S) (V : Scheme.AffineOpenCover.{0} X.actionObj.abelianScheme.X.left)
      (hV : Finite V.I₀) (g : Rationalization.of ((baseChange b).obj X.actionObj.abelianScheme) ≅
        Rationalization.of Y.actionObj.abelianScheme),
      (let := hV; markedHodgeF1 hI V U (mark[X] g) = L.1.1) ∧
      (∀ a : D, comp0 _ _ _ (rationalBaseChangeHom b (X.actionObj.action a).asHom) g.hom =
        comp0 _ _ _ g.hom (Y.actionObj.action a).asHom) ∧
      (WV X).rationalPullback P (Y.dualWitness P) g.hom (homToHom0 Y.polarization) =
        ((1 : ℚˣ) : ℚ) • homToHom0 ((X.dualWitness P).pullbackMap P b (WV X) X.polarization) := by
  obtain ⟨X, m, V, hV, hStep, hAct, hPol⟩ := exists_polarizedLift_of_hodgeStep (P := P)
    hI hm U YQ W j t ht hHodge hSwap hMark L
  let := hV
  have hAct' : ∀ a : D, comp0 _ _ _
      (rationalBaseChangeHom (quotientBaseMap I) (X.actionObj.action a).asHom) (homToHom0 m.hom) =
      comp0 _ _ _ (homToHom0 m.hom) ((Z).actionObj.action a).asHom := hAct
  have hPol' : let WX := X.dualWitness P
      let WX₀ := WX.pullback P (quotientBaseMap I)
      WX.pullbackMap P (quotientBaseMap I) WX₀ X.polarization =
        WX₀.transportMap P m W (Z).polarization := hPol
  have hStep' : markedHodgeF1 hI V U ((rationalization S₀).mapIso m) = L.1.1 := hStep
  exact (exists_residueMark_of_polarizedLift P b i hq Y W j naturality X m hAct' hPol' (WV X)).elim
    fun g h => ⟨X, V, hV, g, (congrArg (markedHodgeF1 hI V U) h.1).trans hStep', h.2.1, h.2.2⟩

end Langlands.Shimura.PEL.PolarizedWeilLevel
