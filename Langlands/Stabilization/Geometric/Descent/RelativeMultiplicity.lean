import Langlands.Stabilization.Geometric.Descent.TwistEquiv
import Langlands.Stabilization.Geometric.Descent.RelativeEllipticity
import Langlands.Stabilization.Geometric.Descent.FibreFourier
import Langlands.Stabilization.Elliptic.AdelicFibreProof
import Langlands.Stabilization.Elliptic.RegularOrbitalDataProof
import Langlands.Stabilization.Singular.RelativeRatio

/-! # Arithmetic multiplicity in the singular Kottwitz normalization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.Relative

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular
open TwistedElliptic.HasseCharacters

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)
  (hs : Function.Surjective (fundamentalGroupMap F (AlgebraicClosure F) I G hI hG i))
  (he : Singular.IsElliptic hI hG i)

local notation "K" => AlgebraicClosure F
local notation "f" => dualCentreMap hI hG i
local notation "W" => kottwitzGroup hI hG i
local notation "C" => DualCentreSha hI ⧸ AddMonoidHom.range (dualCentreShaMap hI hG i)
local notation "R" => NumberFieldHasseKernel.Relative (F := F) i

theorem tau_pos : 0 < relativeTamagawa hI := by
  have : Module.Finite ℤ (fundamentalGroup F I K hI) := (chosenChoice F I hI).atChoice_finite K
  exact Elliptic.tauOne_pos _ _

include hs in
theorem card_twists : Nat.card (twists f) = Nat.card W :=
  Nat.card_congr (twistEquiv hI hG i hs).toEquiv

include hs he in
/-- Count the relative obstruction group without a choice of centralizer or torus. -/
theorem order : Finite W ∧
    relativeTamagawa hG / relativeTamagawa hI * (Nat.card W : ℚ) = (Nat.card C : ℚ) := by
  have : Module.Finite ℤ (fundamentalGroup F I K hI) := (chosenChoice F I hI).atChoice_finite K
  have : Module.Finite ℤ (fundamentalGroup F G K hG) := (chosenChoice F G hG).atChoice_finite K
  have h : Finite (twists f) ∧ relativeTamagawa hG * (relativeTamagawa hI)⁻¹ *
      (Nat.card (twists f) : ℚ) = (Nat.card C : ℚ) :=
    tamagawa_order (centreAction hI) (centreAction hG)
      (Elliptic.centreAction_open (chosenChoice F I hI)) (Elliptic.centreAction_open (chosenChoice F G hG))
      (fundamentalGroupMap F K I G hI hG i) (piMap_galois hI hG i) hs ((elliptic_iff hI hG i).mp he)
  let := h.1
  refine ⟨Finite.of_equiv (twists f) (twistEquiv hI hG i hs).toEquiv, ?_⟩
  rw [div_eq_mul_inv, ← card_twists hI hG i hs]
  exact h.2

include hs he in
theorem ratio : (Nat.card C : ℚ) / Nat.card W = relativeTamagawa hG / relativeTamagawa hI := by
  obtain ⟨hW, h⟩ := order hI hG i hs he
  apply (div_eq_iff (by exact_mod_cast (Nat.card_pos (α := W)).ne')).mpr
  exact h.symm

include hs he in
theorem relative_count : Finite R ∧
    (relativeTamagawa hI : ℝ) * Nat.card R = (relativeTamagawa hG : ℝ) * Nat.card W := by
  obtain ⟨hR, h⟩ := relative_order hI hG i
  refine ⟨hR, ?_⟩
  rw [h]
  have hq : relativeTamagawa hI * (Nat.card C : ℚ) = relativeTamagawa hG * Nat.card W := by
    rw [← (order hI hG i hs he).2, ← mul_assoc, mul_div_cancel₀ _ (tau_pos hI).ne']
  exact_mod_cast hq

open Elliptic

/-- The fibre of localization at an actual rational section. -/
abbrev rationalFibre {z : GeometricClass F G} (x : SectionPoints F G)
    (hx : ConjClasses.mk (extendSection F G K x) = z) :=
  {c : RationalClasses F G z // localize F G z c = localize F G z (rationalClass F G z x hx)}

variable {i} {z : GeometricClass F G} {x : SectionPoints F G}
  (hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z)
  (hi : (G.pointCentralizer x).IsRepresentedBy i)

include hI hG hi in
theorem fibre_relative : Nonempty (rationalFibre x hx ≃ R) := by
  let := hG.isAffineHom
  let := hI.isAffineHom
  let := hI.smooth
  let := hI.connectedSpace
  let := I.geometricallyConnected_of_connected
  exact adelicFibre F G z x hx I i hi

/-- The rational localization fibre as characters of the dual-centre obstruction. -/
def fibreCharacters (hi : (G.pointCentralizer x).IsRepresentedBy i) :
    rationalFibre x hx ≃ AddChar C ℂ :=
  (fibre_relative hI hG hx hi).some.trans (naturality hI hG i).relative

include hi hs he in
/-- Rational and real versions of the elliptic multiplicity at an inhabited fibre. -/
theorem multiplicity : Finite (rationalFibre x hx) ∧ Finite R ∧ Finite W ∧
    Nat.card (rationalFibre x hx) = Nat.card R ∧
    (Nat.card (rationalFibre x hx) : ℚ) / Nat.card W = relativeTamagawa hG / relativeTamagawa hI ∧
    (relativeTamagawa hI : ℝ) * Nat.card R = (relativeTamagawa hG : ℝ) * Nat.card W := by
  obtain ⟨e⟩ := fibre_relative hI hG hx hi
  obtain ⟨hR, h⟩ := relative_count hI hG i hs he
  refine ⟨Finite.of_equiv R e.symm, hR, (order hI hG i hs he).1, Nat.card_congr e, ?_, h⟩
  rw [Nat.card_congr e, (relative_order hI hG i).2]
  exact ratio hI hG i hs he

include hi hs he in
/-- All Fourier components of the adelic fibre use the same Kottwitz multiplicity. -/
theorem fourier {Y : Type*} (a : Y → localKernel (dualCentreRep hI)) (t : Y → ℂ)
    (ht : (Function.support t).Finite) (v : AdelicallyConjugateClasses (F := F) x → Y → ℂ)
    (hv : ∀ c y, v c y = NaturalFibre.pairing hI hG hi c (NaturalFibre.obstruction hI hG i (a y)) * t y)
    (d : Obstruction f) :
    (∑ᶠ c, NaturalFibre.pairing hI hG hi c (-d) * ∑ᶠ y, v c y) =
      (relativeTamagawa hG : ℂ) / (relativeTamagawa hI : ℂ) * (Nat.card W : ℂ) *
        ∑ᶠ y, if NaturalFibre.obstruction hI hG i (a y) = d then t y else 0 := by
  rw [NaturalFibre.project hI hG hi a t ht v hv d, NaturalFibre.class_count hI hG hi]
  have hc : (relativeTamagawa hG : ℂ) / (relativeTamagawa hI : ℂ) * (Nat.card W : ℂ) =
      (Nat.card (Obstruction f) : ℂ) := by exact_mod_cast (order hI hG i hs he).2
  rw [hc]

end Langlands.Stabilization.Geometric.Descent.Parameter.Relative
