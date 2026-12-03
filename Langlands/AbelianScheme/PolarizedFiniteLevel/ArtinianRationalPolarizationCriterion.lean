import Langlands.AbelianScheme.ArtinianMarkedHodgeClassification
import Langlands.AbelianScheme.LocalIsogenyRationalInverse
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianMarkedPolarizationCriterion
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback

/-! # The Hodge step of a rationally marked polarized lift -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2300000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

private def unitSMulIso {S : Scheme.{u}} {A B : AbelianScheme S}
    (r : ℚˣ) (e : Rationalization.of A ≅ Rationalization.of B) :
    Rationalization.of A ≅ Rationalization.of B where
  hom := (r : ℚ) • e.hom
  inv := ((r⁻¹ : ℚˣ) : ℚ) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, e.hom_inv_id, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, e.inv_hom_id, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

variable {P : Prerequisites.{u}} {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  (hm : IsLocalRing.maximalIdeal R * I = ⊥)
  {dual : ArtinianPoincareDualFamily (R := R) P} (tensor : ArtinianPoincareTensorFamily P dual)
  (ht : tensor.Perfect I) (hHodge : tensor.HodgeCompatible I) (hSwap : tensor.PolarizationSwap I hI)
  (hMark : tensor.MarkingCompatible I hI)
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (W : DualWitness (quotientBaseChange I A)) (lam : quotientBaseChange I A ⟶ W.dual P)
  (hp : W.IsPolarization P lam)
  (WB : DualWitness B) (lamB : B ⟶ WB.dual P) (hpB : WB.IsPolarization P lamB)

local notation "q" => quotientBaseMap I
local notation "rat" => rationalization (Spec (CommRingCat.of (R ⧸ I)))
set_option quotPrecheck false in
local notation "WB₀" => WB.pullback P (quotientBaseMap I)
set_option quotPrecheck false in
local notation "lamB₀" => WB.pullbackMap P (quotientBaseMap I) WB₀ lamB

include hm hHodge hSwap hMark hpB in
/-- A polarized lift with a rational similitude as marking gives a
self-annihilating Hodge step in the reference de Rham cohomology. -/
theorem markedHodgeF1_selfOrthogonal_of_rationalSimilitude
    (naturality : DualAbelianBaseChangeNaturalityStatement.{u})
    (e : Rationalization.of (quotientBaseChange I B) ≅ Rationalization.of (quotientBaseChange I A))
    (r : ℚˣ)
    (hr : (WB₀).rationalPullback P W e.hom (homToHom0 lam) = (r : ℚ) • homToHom0 lamB₀) :
    let M := markedHodgeF1 hI V U e
    ∀ y, y ∈ M ↔ ∀ x ∈ M, tensor.polarizationPairing hI ht U W lam hp x y = 0 := by
  let M := markedHodgeLift hI V U e
  obtain ⟨X, m, T, hT, hX⟩ := exists_markedHodgeLift hI U hm M
  let := hT
  let t := (rat).mapIso m
  have hStep : markedHodgeF1 hI T U t = markedHodgeF1 hI V U e := hX
  obtain ⟨g, hg⟩ := (markedHodgeF1_eq_iff hI T V U t e).mp hStep
  let WX := (dual X).witness
  let WX₀ := WX.pullback P q
  let EX := (dual X).quotientIso I WX₀
  let EA := (dual A).quotientIso I W
  let EM := WX₀.mapIso P W m
  let d := (dual A).quotientDualMarking (dual X) I W m
  let a := (dual A).quotientPolarization I W lam
  let := hpB.1.isIso_rationalization_of_localRing
  let F := (g ≪≫ asIso ((rationalization (Spec (CommRingCat.of R))).map lamB)) ≪≫
    WX.rationalMapIso P WB g
  let f := unitSMulIso r F
  have hChange := WX.rationalPullback_baseChange P WB q WX₀ WB₀ naturality g.hom lamB
  have hInv := (WB₀).rationalPullback_inverse_multiple P W e r (homToHom0 lamB₀) (homToHom0 lam) hr
  have hReduced : comp0 _ _ _ (rationalBaseChangeHom q f.hom) (homToHom0 EX.hom) =
      homToHom0 (WX₀.transportMap P m W lam) := by
    calc
      _ = (r : ℚ) • WX₀.rationalPullback P WB₀ (rationalBaseChangeHom q g.hom) (homToHom0 lamB₀) := by
        change comp0 _ _ _
          (rationalBaseChangeHom q ((r : ℚ) • WX.rationalPullback P WB g.hom (homToHom0 lamB)))
          (homToHom0 EX.hom) = _
        simpa only [map_smul, LinearMap.smul_apply] using
          congrArg (fun z => (r : ℚ) • z) hChange
      _ = _ := by
        have hredg : rationalBaseChangeHom q g.hom = comp0 _ _ _ (homToHom0 m.hom) e.inv :=
          congrArg Iso.hom hg
        rw [hredg, DualWitness.rationalPullback_comp, hInv, DualWitness.rationalPullback_smul,
          smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
          DualWitness.rationalPullback_ofHom]
  have hd : d.hom ≫ EA.hom ≫ EM.hom = EX.hom :=
    (dual A).quotientDualMarking_comp (dual X) I W m
  have ha : a ≫ EA.hom ≫ EM.hom = lam ≫ EM.hom := by
    change (lam ≫ EA.inv) ≫ EA.hom ≫ EM.hom = _
    simp
  have hf : comp0 _ _ _ (rationalBaseChangeHom q f.hom) (homToHom0 d.hom) =
      comp0 _ _ _ (homToHom0 m.hom) (homToHom0 a) := by
    let j := (rat).mapIso (EA ≪≫ EM)
    let := j.isIso_hom
    apply (cancel_mono j.hom).mp
    change comp0 _ _ _ (comp0 _ _ _ (rationalBaseChangeHom q f.hom) (homToHom0 d.hom))
      (homToHom0 (EA.hom ≫ EM.hom)) =
        comp0 _ _ _ (comp0 _ _ _ (homToHom0 m.hom) (homToHom0 a))
          (homToHom0 (EA.hom ≫ EM.hom))
    calc
      _ = comp0 _ _ _ (rationalBaseChangeHom q f.hom) (homToHom0 EX.hom) := by
        rw [comp0_assoc, comp0_homToHom0, hd]
      _ = homToHom0 (m.hom ≫ lam ≫ EM.hom) := hReduced
      _ = _ := by rw [comp0_assoc, comp0_homToHom0, ha, comp0_homToHom0]
  have hMarked :
      (hodgeF1 X.X.hom T).comap (deRhamPullbackH1 hI T U m.hom) = markedHodgeF1 hI T U t := by
    unfold markedHodgeF1
    rw [show t.hom = homToHom0 m.hom from rfl, deRhamRationalPullback_ofHom]
  have hSelf := markedHodgeF1_selfOrthogonal_of_rationalPolarizationLift
    hI tensor ht hHodge hSwap hMark U T W lam hp m f hf
  rw [hMarked, hStep] at hSelf
  exact hSelf

end Langlands.AbelianScheme.PolarizedFiniteLevel
