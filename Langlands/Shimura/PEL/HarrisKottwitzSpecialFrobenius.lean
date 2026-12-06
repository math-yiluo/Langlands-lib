import Langlands.Shimura.PEL.HarrisKottwitzSpecializationActions
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import WeilConjectures.AlgebraicGeometry.GeometricFiberFrobenius

/-!
# Frobenius on the geometric special fibre of a place model

The place model's geometric special fibre is a base change of its closed fibre.
The geometric Galois action composed with absolute Frobenius is the base change
of the Frobenius of the closed fibre.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Cohomology.EtaleSmoothProperInertia

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "k" => ResidueField O
local notation "κ" => LocalResidueClosure v

/-- The residue field of the place localization has cardinality given by the prime norm. -/
theorem placeResidueField_card : Nat.card k = residueCardinality v := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let e := IsLocalization.algEquiv v.asIdeal.primeCompl O (Localization.AtPrime v.asIdeal)
  let e' := RingEquiv.ofBijective
    (algebraMap (𝓞 F ⧸ v.asIdeal) v.asIdeal.ResidueField)
    v.asIdeal.bijective_algebraMap_quotient_residueField
  exact Nat.card_congr ((ResidueField.mapEquiv e.toRingEquiv).trans e'.symm).toEquiv

instance placeResidueField_finite : Finite k :=
  Nat.finite_of_card_ne_zero (by
    rw [placeResidueField_card]
    exact (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne')

private abbrev specMap {D E : Type u} [CommRing D] [CommRing E] (φ : D →+* E) :
    Spec (.of E) ⟶ Spec (.of D) :=
  Spec.map (CommRingCat.ofHom φ)

private theorem specMap_comp {D E H : Type u} [CommRing D] [CommRing E] [CommRing H]
    (φ : D →+* E) (ψ : E →+* H) :
    specMap (ψ.comp φ) = specMap ψ ≫ specMap φ := by
  rw [← Spec.map_comp]
  rfl

local notation "tA" => specMap (valuationSubringToLocalClosureIntegers v)
local notation "ts" => specMap (residue A)
local notation "t₀" => specMap (residue O)
local notation "tκ" => specMap (localGeometricResidueMap v)
local notation "aκ" g:max => specMap (RingEquiv.toRingHom (AlgEquiv.toRingEquiv (localResidueAction v g)))

private theorem geometricResiduePoint_comp : tκ ≫ t₀ = ts ≫ tA := by
  rw [← specMap_comp, ← specMap_comp, localGeometricResidueMap_comp_residue]

private theorem residueAction_comp_geometricResidueMap (g : LocalGroup v) :
    (localResidueAction v g).toRingHom.comp (localGeometricResidueMap v) =
      localGeometricResidueMap v := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective (R := O) x
  change ((localResidueAction v g).toRingHom.comp
    ((localGeometricResidueMap v).comp (residue O))) y =
      ((localGeometricResidueMap v).comp (residue O)) y
  rw [localGeometricResidueMap_comp_residue, ← RingHom.comp_assoc,
    localClosureIntegerAut_comp_residue, RingHom.comp_assoc, localClosureIntegerAut_comp_base]

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))

/-- The closed fibre of a place model, over the residue field of the place localization. -/
abbrev placeClosedFibre : Scheme.{u} := pullback f t₀

/-- The structural morphism of the closed fibre. -/
abbrev placeClosedFibreStructure : placeClosedFibre v f ⟶ Spec (.of k) := pullback.snd f t₀

/-- The projection of the geometric special fibre to the spectrum of the local residue closure. -/
abbrev placeGeometricSpecialToResidueClosure : placeGeometricSpecialFibre v f ⟶ Spec (.of κ) :=
  pullback.snd (pullback.snd f tA) ts

local notation "X₀" => placeClosedFibre v f
local notation "Xs" => placeGeometricSpecialFibre v f
local notation "f₀" => placeClosedFibreStructure v f
local notation "pκ" => placeGeometricSpecialToResidueClosure v f
local notation "pS" => placeGeometricSpecialProjection v f

private theorem placeGeometricSpecial_pullback_to_model : IsPullback pS pκ f (tκ ≫ t₀) := by
  rw [geometricResiduePoint_comp]
  exact (IsPullback.of_hasPullback (pullback.snd f tA) ts).paste_horiz
    (IsPullback.of_hasPullback f tA)

/-- The projection of the geometric special fibre to the closed fibre of the place model. -/
def placeGeometricSpecialToClosedFibre : Xs ⟶ X₀ :=
  pullback.lift pS (pκ ≫ tκ) (by
    rw [Category.assoc]
    exact (placeGeometricSpecial_pullback_to_model v f).w)

local notation "p₀" => placeGeometricSpecialToClosedFibre v f

@[reassoc (attr := simp)]
theorem placeGeometricSpecialToClosedFibre_fst : p₀ ≫ pullback.fst f t₀ = pS := by
  simp [placeGeometricSpecialToClosedFibre]

@[reassoc (attr := simp)]
theorem placeGeometricSpecialToClosedFibre_snd : p₀ ≫ f₀ = pκ ≫ tκ := by
  simp [placeGeometricSpecialToClosedFibre]

/-- The chosen geometric special fibre is a base change of the closed fibre. -/
theorem placeGeometricSpecial_isPullback : IsPullback p₀ pκ f₀ tκ := by
  apply IsPullback.of_right _ (placeGeometricSpecialToClosedFibre_snd v f)
    (IsPullback.of_hasPullback f t₀)
  rw [placeGeometricSpecialToClosedFibre_fst]
  exact placeGeometricSpecial_pullback_to_model v f

/-- The residue action preserves the projection to the closed fibre. -/
@[reassoc]
theorem placeGeometricSpecialMap_closed (g : LocalGroup v) :
    placeGeometricSpecialMap v f g ≫ p₀ = p₀ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, placeGeometricSpecialToClosedFibre_fst, placeGeometricSpecialMap_over]
  · rw [Category.assoc, placeGeometricSpecialToClosedFibre_snd,
      placeGeometricSpecialMap_residue_assoc, ← specMap_comp,
      residueAction_comp_geometricResidueMap]

local notation "p" => ringChar k
local notation "e" => FiniteField.frobeniusExponent k
local notation "hp" => FiniteField.ringChar_prime k

private theorem residueClosure_char : (p : κ) = 0 := by
  rw [← map_natCast (localGeometricResidueMap v), ringChar.Nat.cast_ringChar, map_zero]

private theorem residueSpectrum_char : (p : Γ(Spec (.of κ), ⊤)) = 0 :=
  Scheme.isOfCharacteristic_Spec (residueClosure_char v)

private theorem closedFibre_char : (p : Γ(X₀, ⊤)) = 0 :=
  Scheme.isOfCharacteristic_of_hom_spec f₀

/-- The geometric special fibre has the characteristic of the place's residue field. -/
theorem placeGeometricSpecial_char : (p : Γ(Xs, ⊤)) = 0 :=
  Scheme.IsOfCharacteristic.of_hom (closedFibre_char v f) p₀

/-- The absolute cardinality-power Frobenius on the chosen geometric special fibre. -/
def placeGeometricSpecialAbsoluteFrobenius (j : ℕ) : Xs ⟶ Xs :=
  (Xs).iterateFrobenius hp (placeGeometricSpecial_char v f) (e * j)

private theorem modelFrobenius_pow_eq_iterate (j : ℕ) :
    End.asHom (End.of (f₀).modelFrobenius ^ j) = (X₀).iterateFrobenius hp (closedFibre_char v f) (e * j) := by
  induction j with
  | zero => rw [pow_zero, End.one_asHom, mul_zero, Scheme.iterateFrobenius_zero]
  | succ j ih =>
    rw [pow_succ', End.mul_asHom, ih, Nat.mul_succ, Scheme.iterateFrobenius_add]
    rfl

private theorem modelFrobenius_pow_over (j : ℕ) :
    End.asHom (End.of (f₀).modelFrobenius ^ j) ≫ f₀ = f₀ := by
  induction j with
  | zero => rw [pow_zero, End.one_asHom, Category.id_comp]
  | succ j ih => rw [pow_succ, End.mul_asHom, Category.assoc, ih, Scheme.Hom.modelFrobenius_comp]

/-- The `j`-th power of the closed fibre's Frobenius, base changed to the residue closure. -/
def placeGeometricSpecialFrobenius (j : ℕ) : Xs ⟶ Xs :=
  (placeGeometricSpecial_isPullback v f).lift (p₀ ≫ End.asHom (End.of (f₀).modelFrobenius ^ j)) pκ
    (by rw [Category.assoc, modelFrobenius_pow_over, placeGeometricSpecialToClosedFibre_snd])

@[reassoc (attr := simp)]
theorem placeGeometricSpecialFrobenius_closed (j : ℕ) :
    placeGeometricSpecialFrobenius v f j ≫ p₀ = p₀ ≫ End.asHom (End.of (f₀).modelFrobenius ^ j) := by
  simp [placeGeometricSpecialFrobenius]

@[reassoc (attr := simp)]
theorem placeGeometricSpecialFrobenius_residue (j : ℕ) :
    placeGeometricSpecialFrobenius v f j ≫ pκ = pκ := by
  simp [placeGeometricSpecialFrobenius]

private theorem residueSpectrum_geometricFrobenius_comp_iterate (j : ℕ) :
    aκ (geometricFrobeniusLift v ^ j) ≫ (Spec (.of κ)).iterateFrobenius hp
      (residueSpectrum_char v) (e * j) = 𝟙 _ := by
  have hψ : iterateFrobeniusOfPrime (CommRingCat.of κ) hp (residueClosure_char v) (e * j) =
      (localResidueAction v ((geometricFrobeniusLift v ^ j)⁻¹)).toRingHom := by
    apply RingHom.ext
    intro x
    rw [iterateFrobeniusOfPrime_apply]
    change x ^ (p ^ (e * j)) = localResidueAction v ((geometricFrobeniusLift v ^ j)⁻¹) x
    rw [localResidueAction_geometricFrobeniusLift_pow_inv_apply, pow_mul,
      ← FiniteField.card_eq_ringChar_pow_frobeniusExponent, placeResidueField_card]
  rw [Scheme.iterateFrobenius_Spec hp _ (residueClosure_char v), hψ, ← specMap_comp]
  have h : (localResidueAction v (geometricFrobeniusLift v ^ j)).toRingHom.comp
      (localResidueAction v ((geometricFrobeniusLift v ^ j)⁻¹)).toRingHom = RingHom.id κ := by
    apply RingHom.ext
    intro x
    change localResidueAction v (geometricFrobeniusLift v ^ j)
      (localResidueAction v ((geometricFrobeniusLift v ^ j)⁻¹) x) = x
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  rw [h]
  exact Spec.map_id _

/-- The residue action of geometric Frobenius followed by absolute Frobenius gives the
base-changed power of the closed fibre's Frobenius. -/
theorem placeGeometricSpecialMap_comp_absoluteFrobenius (j : ℕ) :
    placeGeometricSpecialMap v f (geometricFrobeniusLift v ^ j) ≫
      placeGeometricSpecialAbsoluteFrobenius v f j = placeGeometricSpecialFrobenius v f j := by
  apply (placeGeometricSpecial_isPullback v f).hom_ext
  · rw [Category.assoc, placeGeometricSpecialAbsoluteFrobenius, ← Scheme.comp_iterateFrobenius,
      placeGeometricSpecialMap_closed_assoc, placeGeometricSpecialFrobenius_closed,
      modelFrobenius_pow_eq_iterate]
  · rw [Category.assoc, placeGeometricSpecialAbsoluteFrobenius,
      ← Scheme.comp_iterateFrobenius hp pκ (residueSpectrum_char v),
      placeGeometricSpecialMap_residue_assoc, residueSpectrum_geometricFrobenius_comp_iterate,
      Category.comp_id, placeGeometricSpecialFrobenius_residue]

end Langlands.Shimura.PEL.HarrisKottwitz
