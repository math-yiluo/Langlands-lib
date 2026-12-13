import Langlands.BaseChange.CyclicSphericalBlockExpansion
import Langlands.BaseChange.CyclicSteinbergOrderSliceTrace
import Langlands.BaseChange.CyclicSteinbergRotationTrace
import Langlands.BaseChange.EllipticOrbitalIntegral
import Langlands.Group.GL.RankOneDeterminant
import Langlands.JacquetLanglands.LocalValueDensity
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof

/-! # The unramified trace of the cyclic product with rows of size one -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicSpherical

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk HarmonicAnalysis Hecke
open CyclicCenteredSteinberg CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace
  CyclicPrincipalSeriesRowFactorization MeasureTheory JacquetLanglands Geometric
  ParabolicConstantTerm InducedRotationCosetTrace

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "K" => F.Carrier

private theorem section_one (z : ℂˣ) (g : GeneralLinear 1 K) :
    sphericalPrincipalSeriesSection F (r := 0) (fun _ => z) g =
      ((T).determinantUnramifiedCharacter 1 z g : ℂ) := by
  have h := sphericalPrincipalSeriesSection_borel F (r := 0) (fun _ => z)
    ((borelShape 0).scalarParabolic K (determinant g))
  rw [BlockShape.coe_scalarParabolic, scalar_determinant_rankOne,
    (T).parabolicHalfModulus_scalarParabolic, Units.val_one, one_mul,
    Fin.prod_univ_one, BlockShape.leviProjection_scalarParabolic] at h
  change _ = (Unramified.character F z (determinant (scalar (determinant g) : GeneralLinear 1 K)) : ℂ) at h
  rw [scalar_determinant_rankOne] at h
  exact h

private theorem rankOne_trace (z : ℂˣ)
    (hρ : IsAdmissible (twist ((T).determinantUnramifiedCharacter 1 z)
      (steinberg.{u,v} F 0).representation))
    (ω : SphericalHeckeAlgebra F 0 →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter F 0 (Eigenvalues.ofTuple (fun _ => z)) ω)
    (f : SphericalHeckeAlgebra F 0) :
    Character.distribution (sphericalHaar F 0) _ hρ f.val = ω f := by
  rw [satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F _ ω hω]
  refine (HasLocalValue.integrable_mul_and_eq_integral (U := Set.univ)
    (θ := sphericalPrincipalSeriesSection F (r := 0) (fun _ => z)) ?_ f.val
    (Set.subset_univ _)).2
  intro g _
  have hg : IsRegularElliptic g := by
    apply isRegularElliptic_of_isRegularSemisimple_one
    rw [← scalar_determinant_rankOne g]
    change ((Matrix.diagonal fun _ : Fin 1 => (determinant g : K)).charpoly).Separable
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_one]
    exact Polynomial.separable_X_sub_C
  have h := HasCharacterValue.twist _ ((T).isOpen_ker_determinantUnramifiedCharacter 1 z)
    hρ (steinberg_ellipticCharacter.{u,v} F 0 g hg)
  rw [pow_zero, mul_one] at h
  rw [section_one]
  exact h (sphericalHaar F 0)

open Finset _root_.Polynomial in
private theorem euler_rows {r : ℕ} (hr : 0 < r) (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r) :
    (∏ i : Fin r, (Eigenvalues.ofTuple (fun _ : Fin 1 => ζ ^ i.val)).eulerPolynomial) =
      1 - X ^ r := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  simp only [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_one, Units.val_pow_eq_pow_val]
  have hC : IsPrimitiveRoot (C (ζ : ℂ)) r := hζ.map_of_injective C_injective
  have h := hC.pow_sub_pow_eq_prod_sub_mul 1 X hr
  rw [one_pow] at h
  rw [h]
  refine prod_nbij (fun i : Fin r => C ((ζ : ℂ) ^ i.val)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [Polynomial.mem_nthRootsFinset hr, ← map_pow, ← pow_mul]
    rw [(hζ.pow_eq_one_iff_dvd (i.val * r)).mpr (dvd_mul_left r i.val), map_one]
  · intro i _ j _ hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt (C_injective hij))
  · intro z hz
    obtain ⟨i, hi, he⟩ := hC.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hr _).mp hz)
    exact ⟨⟨i, hi⟩, mem_univ _, (map_pow C (ζ : ℂ) i).trans he⟩

theorem spherical_mass (d : ℕ) :
    sphericalHaar F d (standardMaximalCompact K (d + 1)) = 1 := by
  rw [← coe_sphericalOpenSubgroup F d]
  exact sphericalHaar_self F d

open _root_.Polynomial in
set_option maxHeartbeats 6500000 in
theorem rowTrace {m r : ℕ} (h : m + 1 = r * 1) (hr : 0 < r)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (hP : IsAdmissible (centeredSteinbergProduct.{u,v} F h Nat.one_pos hr ζ))
    (s : Eigenvalues (m + 1)) (hs : s.eulerPolynomial = 1 - X ^ r)
    (ω : SphericalHeckeAlgebra F m →ₐ[ℂ] ℂ) (hω : IsSatakeCharacter F m s ω)
    (φ : SphericalHeckeAlgebra F m) :
    Character.distribution (sphericalHaar F m) _ hP φ.val = ω φ := by
  classical
  have hsum : ∑ _ : Fin r, (0 + 1 : ℕ) = m + 1 := by simp [h]
  let B := succBlockShape (fun _ : Fin r => 0) hsum
  let ρ (i : Fin B.length) :=
    twist ((T).determinantUnramifiedCharacter 1 (ζ ^ i.val))
      (steinberg.{u,v} F 0).representation
  have hρ (i : Fin B.length) : IsAdmissible (ρ i) :=
    (isAdmissible_twist_iff _ _ ((T).isOpen_ker_determinantUnramifiedCharacter 1
      (ζ ^ i.val))).mpr (steinberg_properties F 0).2.isAdmissible
  let μM := orbitalDescentLeviHaar K B
  let : μM.IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure K B
  have hμM := orbitalDescentLeviHaar_integral K B
  let μi : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) K) := fun _ => sphericalHaar F 0
  let : ∀ i, (μi i).IsHaarMeasure := fun _ => inferInstanceAs (sphericalHaar F 0).IsHaarMeasure
  let : ∀ i : Fin B.length, IsTopologicalGroup (GeneralLinear (B.size i) K) :=
    fun i => (T).generalLinearTopologicalGroup (B.size i)
  let : IsTopologicalGroup (B.Levi K) := (T).leviTopologicalGroup B
  let D : Distribution (B.Levi K) :=
    Character.distribution (G := B.Levi K) μM (B.blockTensor ρ)
      (FiniteTensor.isAdmissible_external ρ hρ)
  refine (distribution_normalizedProductInduced B ρ hρ (sphericalHaar F m)
    (spherical_mass F m) μM hμM φ.val).trans ?_
  change D (normalizedParabolicConstantTerm K B φ.val) = _
  obtain ⟨N, f, hf, he⟩ := blockSatakeConcatenation F (m := fun _ : Fin r => 0) hsum φ
  let t (i : Fin r) := Eigenvalues.ofTuple (fun _ : Fin 1 => ζ ^ i.val)
  choose η hη using fun i => (satakeCharacter p F 0).1 (t i)
  have hct : normalizedParabolicConstantTerm K B φ.val =
      ∑ j, SchwartzBruhat.piTensor (fun i => (f j i).val) := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact hf x
  rw [hct, map_sum, he s t ω η hω hη (hs.trans (euler_rows hr ζ hζ).symm)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (distribution_external_piTensor_of_mass
    (H := fun i : Fin B.length => GeneralLinear (B.size i) K)
    (fun i => (standardMaximalCompact K (B.size i) : Set (GeneralLinear (B.size i) K)))
    μM μi (by
      have hset : Set.univ.pi (fun i : Fin B.length =>
          (standardMaximalCompact K (B.size i) : Set _)) =
          {l : B.Levi K | ∀ i, l i ∈ standardMaximalCompact K (B.size i)} :=
        Set.ext fun _ => Set.mem_univ_pi
      rw [hset]
      exact hμM) (fun _ => spherical_mass F 0) ρ hρ (fun i => (f j i).val)).trans ?_
  exact Finset.prod_congr rfl fun i _ => rankOne_trace F (ζ ^ i.val) (hρ i) (η i) (hη i) (f j i)

open _root_.Polynomial in
private theorem exists_rowSpectrum (m : ℕ) :
    ∃ s : Eigenvalues (m + 1), s.eulerPolynomial = 1 - X ^ (m + 1) := by
  let t := Eigenvalues.ofTuple (fun _ : Fin 1 => (1 : ℂˣ))
  have ht : t.eulerPolynomial = 1 - X := by simp [t, Eigenvalues.eulerPolynomial_ofTuple]
  obtain ⟨s, hs⟩ := exists_expandedEulerPolynomial (Nat.succ_pos m)
    (show m + 1 = (0 + 1) * (m + 1) by simp) t
  exact ⟨s, by rw [hs, ht, map_sub, map_one, expand_X]⟩

/-- The Satake character with Euler polynomial `1 - X^(m+1)`. -/
def rowEval (m : ℕ) : SphericalHeckeAlgebra F m →ₐ[ℂ] ℂ :=
  ((satakeCharacter p F m).1 (exists_rowSpectrum m).choose).choose

theorem rowTrace_eval {m r : ℕ} (h : m + 1 = r * 1) (hr : 0 < r)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (hP : IsAdmissible (centeredSteinbergProduct.{u,v} F h Nat.one_pos hr ζ))
    (φ : SphericalHeckeAlgebra F m) :
    Character.distribution (sphericalHaar F m) _ hP φ.val = rowEval F m φ := by
  refine rowTrace F h hr ζ hζ hP (exists_rowSpectrum m).choose ?_ _
    ((satakeCharacter p F m).1 _).choose_spec φ
  exact (exists_rowSpectrum m).choose_spec.trans (by rw [h, mul_one])

open _root_.Polynomial in
theorem rowEval_transfer (E : PadicField.{v} p) {m r : ℕ} (h : m + 1 = r)
    {b : SphericalHeckeAlgebra F m →ₐ[ℂ] SphericalHeckeAlgebra E 0}
    (hb : IsUnramifiedInductionHeckeHom F E r m 0 b) (φ : SphericalHeckeAlgebra F m) :
    rowEval F m φ = rowEval E 0 (b φ) := by
  refine (DFunLike.congr_fun (hb (exists_rowSpectrum m).choose (exists_rowSpectrum 0).choose
    (rowEval F m) (rowEval E 0) ?_ ((satakeCharacter p F m).1 _).choose_spec
    ((satakeCharacter p E 0).1 _).choose_spec) φ).symm
  rw [(exists_rowSpectrum m).choose_spec, (exists_rowSpectrum 0).choose_spec,
    pow_one, map_sub, map_one, expand_X, h]

end Langlands.BaseChange.CyclicSpherical
