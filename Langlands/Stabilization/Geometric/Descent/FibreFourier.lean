import Langlands.Stabilization.TwistedElliptic.NaturalHasse
import Langlands.Stabilization.Geometric.Descent.ParameterTorus
import Langlands.GroupScheme.GeometricConnectedness

/-! # Fourier projections on a rational conjugacy fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.ProfiniteCohomology
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.Parameter.NaturalFibre

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular
open TwistedElliptic.HasseCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G)
  {i : I ⟶ G} {x : rationalPoints G}
  (hi : (G.pointCentralizer x).IsRepresentedBy i)

local notation "f" => dualCentreMap hI hG i
local notation "C" => Obstruction f
local notation "R" => AdelicallyConjugateClasses (F := F) x

/-- The rational classes in the adelic class, identified with characters of
the obstruction group using the natural family of Hasse pairings. -/
def pairing (hi : (G.pointCentralizer x).IsRepresentedBy i) : R ≃ AddChar C ℂ := by
  let := hG.isAffineHom
  let := hI.smooth
  let := hI.isAffineHom
  let := hI.connectedSpace
  let := I.geometricallyConnected_of_connected
  exact (adelicallyConjugateClassesEquivRelativeHasseKernel hi).trans (naturality hI hG i).relative

theorem pairing_apply [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom]
    [GeometricallyConnected I.X.hom] (c : R) (b : DualCentreSha hI) :
    pairing hI hG hi c (QuotientAddGroup.mk' (Coefficient.shaMap f).range b) =
      (reductive hI).equiv (adelicallyConjugateClassesEquivRelativeHasseKernel hi c).val b := rfl

/-- Obstruction of a locally trivial cocycle on the descendant centre. -/
def obstruction (i : I ⟶ G) (a : localKernel (dualCentreRep hI)) :
    Obstruction (dualCentreMap hI hG i) :=
  QuotientAddGroup.mk' (Coefficient.shaMap (dualCentreMap hI hG i)).range
    ⟨cohomologyπ _ 1 a.val, a.property⟩

theorem obstruction_zero (a : localKernel (dualCentreRep hI)) :
    obstruction hI hG i a = 0 ↔ (lifts f a.val).Nonempty :=
  obstruction_zero_iff _ a.val a.property

theorem obstruction_surjective : Function.Surjective (obstruction hI hG i) := by
  intro b
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (Coefficient.shaMap f).range b
  obtain ⟨a, ha⟩ := cohomologyπ_surjective (dualCentreRep hI) 1 c.val
  have h : a ∈ localKernel (dualCentreRep hI) := by
    change cohomologyπ _ 1 a ∈ shaOne (dualCentreRep hI)
    rw [ha]
    exact c.property
  exact ⟨⟨a, h⟩, congrArg (QuotientAddGroup.mk' (Coefficient.shaMap f).range)
    (Subtype.ext ha)⟩

theorem obstruction_eq_iff (a d : localKernel (dualCentreRep hI)) :
    obstruction hI hG i a = obstruction hI hG i d ↔ (lifts f (a - d).val).Nonempty := by
  rw [← obstruction_zero, ← sub_eq_zero]
  unfold obstruction
  rw [← map_sub]
  have he : (⟨cohomologyπ _ 1 a.val, a.property⟩ : shaOne (dualCentreRep hI)) -
      ⟨cohomologyπ _ 1 d.val, d.property⟩ =
      ⟨cohomologyπ _ 1 (a - d).val, (a - d).property⟩ :=
    Subtype.ext (map_sub (cohomologyπ (dualCentreRep hI) 1).hom a.val d.val).symm
  rw [he]

theorem finite_obstruction : Finite C := by
  let : Finite (shaOne (dualCentreRep hI)) := TwistedElliptic.finite_dualCentreSha hI
  infer_instance

include hI hG hi in
theorem finite_classes : Finite R := by
  let := finite_obstruction hI hG (i := i)
  let := Fintype.ofFinite C
  exact Finite.of_equiv _ (pairing hI hG hi).symm

include hi in
theorem class_count : Nat.card R = Nat.card C := by
  let := finite_obstruction hI hG (i := i)
  let := Fintype.ofFinite C
  rw [Nat.card_congr (pairing hI hG hi), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    AddChar.card_eq]

/-- Orthogonality against the character at the negative of a prescribed
obstruction. -/
theorem orthogonality (b d : C) :
    (∑ᶠ c : R, pairing hI hG hi c (-b) * pairing hI hG hi c d) =
      if d = b then (Nat.card R : ℂ) else 0 := by
  let := finite_obstruction hI hG (i := i)
  let := Fintype.ofFinite C
  let := finite_classes hI hG hi
  let := Fintype.ofFinite R
  simp_rw [← AddChar.map_add_eq_mul]
  rw [finsum_eq_sum_of_fintype, Fintype.sum_equiv (pairing hI hG hi) _
    (fun χ => χ (-b + d)) (fun _ => rfl), AddChar.sum_apply_eq_ite, class_count hI hG hi,
    Nat.card_eq_fintype_card, add_comm (-b), ← sub_eq_add_neg]
  exact if_congr sub_eq_zero rfl rfl

/-- Under the relative phase law, each obstruction component of the reference
sum is recovered by weighting the rational classes. -/
theorem project {Y : Type*} (a : Y → localKernel (dualCentreRep hI)) (t : Y → ℂ)
    (ht : (Function.support t).Finite) (v : R → Y → ℂ)
    (hv : ∀ c y, v c y = pairing hI hG hi c (obstruction hI hG i (a y)) * t y) (b : C) :
    (∑ᶠ c : R, pairing hI hG hi c (-b) * ∑ᶠ y, v c y) =
      (Nat.card R : ℂ) * ∑ᶠ y, if obstruction hI hG i (a y) = b then t y else 0 := by
  let := finite_classes hI hG hi
  let := Fintype.ofFinite R
  have hr (c : R) : Function.support (v c) ⊆ ↑ht.toFinset := by
    intro y hy
    apply ht.mem_toFinset.mpr
    exact fun hz => hy ((hv c y).trans (by rw [show t y = 0 from hz, mul_zero]))
  have hs : Function.support (fun y => if obstruction hI hG i (a y) = b then t y else 0) ⊆
      ↑ht.toFinset := by
    intro y hy
    apply ht.mem_toFinset.mpr
    intro hz
    apply hy
    simp only [show t y = 0 from hz, ite_self]
  rw [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ hs]
  rw [Finset.mul_sum]
  simp_rw [fun c => finsum_eq_sum_of_support_subset _ (hr c), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hv, ← mul_assoc]
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, orthogonality, ite_mul, mul_ite, zero_mul,
    mul_zero]

/-- A reference cocycle selects the terms whose differences from it lift. -/
theorem project_difference {Y : Type*} (a : Y → localKernel (dualCentreRep hI)) (t : Y → ℂ)
    (ht : (Function.support t).Finite) (v : R → Y → ℂ)
    (hv : ∀ c y, v c y = pairing hI hG hi c (obstruction hI hG i (a y)) * t y)
    (d : localKernel (dualCentreRep hI)) :
    (∑ᶠ c : R, pairing hI hG hi c (-(obstruction hI hG i d)) * ∑ᶠ y, v c y) =
      (Nat.card R : ℂ) * ∑ᶠ y, if (lifts f (a y - d).val).Nonempty then t y else 0 := by
  simpa only [obstruction_eq_iff] using project hI hG hi a t ht v hv (obstruction hI hG i d)

include hI hG hi in
/-- The scalar from an elliptic torus presentation is the rational fibre size. -/
theorem multiplicity (E : EllipticPresentation x) :
    (tamagawaFactor (chosenChoice F G hG) : ℂ) * (tamagawaFactor (chosenChoice F I hI) : ℂ)⁻¹ *
      (Nat.card (twists f) : ℂ) = (Nat.card R : ℂ) := by
  let := hG.isAffineHom
  rw [class_count hI hG hi]
  exact_mod_cast (E.order hi hI hG).2

/-- The zero obstruction component gives the unrestricted rational class
sum with the elliptic multiplicity. -/
theorem expand {Y : Type*} (a : Y → localKernel (dualCentreRep hI)) (t : Y → ℂ)
    (ht : (Function.support t).Finite) (v : R → Y → ℂ)
    (hv : ∀ c y, v c y = pairing hI hG hi c (obstruction hI hG i (a y)) * t y)
    (E : EllipticPresentation x) :
    (tamagawaFactor (chosenChoice F G hG) : ℂ) * (tamagawaFactor (chosenChoice F I hI) : ℂ)⁻¹ *
      (Nat.card (twists f) : ℂ) *
        (∑ᶠ y, if (lifts f (a y).val).Nonempty then t y else 0) =
      ∑ᶠ c, ∑ᶠ y, v c y := by
  rw [multiplicity hI hG hi E]
  simpa only [neg_zero, AddChar.map_zero_eq_one, one_mul, obstruction_zero] using
    (project hI hG hi a t ht v hv 0).symm

end Langlands.Stabilization.Geometric.Descent.Parameter.NaturalFibre
