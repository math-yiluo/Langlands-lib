import Langlands.BaseChange.GeneralLinearRationalMatrixHeight
import Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessStatement
import Langlands.BaseChange.EllipticConjugationHeightBound
import Langlands.BaseChange.GeneralLinearMinorWeightBound
import Langlands.BaseChange.SphericalBiInvariantAverage
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.Analysis.Local.ModularCompactAverage
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing

/-! # Finite orbital integrals of the Schwartz majorant near a regular elliptic element -/

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.BaseChange

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped ValuativeRel _root_.CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
  Langlands.HarishChandraSchwartz JacquetLanglands Aubert.General
  Aubert.General.RationalPointFamily

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalWeightsSecondCountable

universe u

/-- If `a ≤ D b` with `a, D > 0`, then `b^(-r) ≤ D^r a^(-r)` for `r ≥ 0`. -/
theorem rpow_neg_le_mul_rpow_neg_of_le_mul {a b D r : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hr : 0 ≤ r) (h : a ≤ D * b) : b ^ (-r) ≤ D ^ r * a ^ (-r) := by
  have hb : a / D ≤ b := by
    rw [div_le_iff₀ hD]
    linarith [mul_comm D b]
  calc b ^ (-r) ≤ (a / D) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (div_pos ha hD) hb (neg_nonpos.mpr hr)
    _ = D ^ r * a ^ (-r) := by
        rw [Real.div_rpow ha.le hD.le, Real.rpow_neg hD.le, div_inv_eq_mul, mul_comm]

section Window

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]

/-- An integral over `G / Z` of a function of `q.out * x * q.out⁻¹` against the window measure
of `m` is at most the integral over the determinant window of the same function of
`g * x * g⁻¹` against `m`: a representative of `gZ` differs from `g` by a central element. -/
theorem lintegral_windowMeasure_conj_le (m : Measure (GeneralLinear n F))
    (f : GeneralLinear n F → ℝ≥0∞) (x : GeneralLinear n F) :
    ∫⁻ q, f (Quotient.out q * x * (Quotient.out q)⁻¹) ∂windowMeasure F n m ≤
      ∫⁻ g in degreeWindow (determinantOrder F n) n 0, f (g * x * g⁻¹) ∂m := by
  rw [windowMeasure]
  refine (lintegral_map_le _ QuotientGroup.continuous_mk.measurable.aemeasurable).trans_eq ?_
  refine lintegral_congr fun g => ?_
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (GeneralLinear n F)) g
  have hzx : (z : GeneralLinear n F) * x = x * z := (Subgroup.mem_center_iff.mp z.2 x).symm
  have h : Quotient.out (QuotientGroup.mk g : GeneralLinear n F ⧸ Subgroup.center _) * x *
      (Quotient.out (QuotientGroup.mk g : GeneralLinear n F ⧸ Subgroup.center _))⁻¹ =
      g * x * g⁻¹ := by
    rw [hz]
    calc g * z * x * (g * z)⁻¹ = g * ((z : GeneralLinear n F) * x) * (z : GeneralLinear n F)⁻¹ *
          g⁻¹ := by group
      _ = g * (x * z) * (z : GeneralLinear n F)⁻¹ * g⁻¹ := by rw [hzx]
      _ = g * x * g⁻¹ := by group
  exact congrArg f h

end Window

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "𝔾" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
local notation "eG" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F

variable [IsAffineHom (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]
  [LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom]

/-- **Finiteness at some point of an open set of elliptic elements.** Let `W ⊆ GL_n(F)` be a
nonempty compact open set of elements with irreducible characteristic polynomial, `m` a Haar
measure on `H = 𝔾(F)` invariant on both sides, `Ξ` Harish-Chandra's spherical function on `H`
for a good maximal compact subgroup `K` of integral matrices, and `r ≥ 0` with
`Ξ² (1 + σ)^(-r)` integrable on `H`. Then at some `x ∈ W` the integral over `G / Z` (for the
window measure of the image of `m`) of `Ξ_minor(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r)` is finite.

The proof bounds the integral of these orbital integrals over `W`: after the comparison
`Ξ_minor ≤ Ξ` and the height bound `1 + σ(g) ≤ D (1 + σ(g x g⁻¹))`, the integral over `x` is
enlarged to the bi-`K`-invariant set `C = K W K`, where the functional equation of `Ξ` gives
`∫_C Ξ(h y h⁻¹) dy = Ξ(h)² ∫_C Ξ`. -/
theorem exists_lintegral_windowMeasure_ne_top [Nonempty (Fin n)] (hn : 0 < n)
    (ν : cocharacterLattice 𝔻)
    (hν : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν))
    {K : Subgroup (rationalPoints 𝔾)} (hKo : IsOpen (K : Set (rationalPoints 𝔾)))
    (hKc : IsCompact (K : Set (rationalPoints 𝔾)))
    (hPK : IsIwasawaPair (standardParabolicPoints iD ν ∅) K)
    (hK : ∀ k ∈ K, entryNorm F n ((eG k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1)
    (hinv : ∀ g, rationalXi hKc hPK g⁻¹ = rationalXi hKc hPK g)
    (m : Measure (rationalPoints 𝔾)) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {r : ℝ} (hr : 0 ≤ r)
    (hL2 : ∫⁻ h, ENNReal.ofReal (rationalXi hKc hPK h ^ 2 *
      (1 + rationalHeight (F := F) (𝟙 𝔾) h) ^ (-r)) ∂m < ⊤)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    {W : Set (GeneralLinear n F)} (hWo : IsOpen W) (hWc : IsCompact W) (hWne : W.Nonempty)
    (hWe : ∀ x ∈ W, Irreducible (x : Matrix (Fin n) (Fin n) F).charpoly) :
    ∃ x ∈ W, ∫⁻ q, ENNReal.ofReal
      (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
        (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r))
        ∂windowMeasure F n (m.map eG) ≠ ⊤ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  set Ξ := rationalXi hKc hPK with hΞdef
  set σ : rationalPoints 𝔾 → ℝ := rationalHeight (F := F) (𝟙 𝔾) with hσdef
  have hΞc : Continuous Ξ := continuous_rationalXi hKo hKc hPK
  have hΞ0 : ∀ g, 0 ≤ Ξ g := rationalXi_nonneg hKc hPK
  have hsph : ∀ a b, ∫ k : K, Ξ (a * k * b) ∂normalizedHaar K = Ξ a * Ξ b :=
    integral_rationalXi_mul_mul hKo hKc hPK
  have hσc : Continuous σ := continuous_rationalHeight _
  have hσ0 : ∀ h, 0 ≤ σ h := rationalHeight_nonneg _
  have hσe : ∀ h, matrixHeight F n (eG h) = σ h := fun h => by
    have := rationalHeight_id_eq_matrixHeight (eG h)
    rw [(eG).symm_apply_apply] at this
    exact this.symm
  set S : rationalPoints 𝔾 → ℝ := fun h => (1 + σ h) ^ (-r) with hSdef
  have hSc : Continuous S :=
    (continuous_const.add hσc).rpow_const fun h =>
      Or.inl (ne_of_gt (show (0 : ℝ) < 1 + σ h by linarith [hσ0 h]))
  have hS0 : ∀ h, 0 ≤ S h := fun h => Real.rpow_nonneg (by linarith [hσ0 h]) _
  obtain ⟨D, hD1, hD⟩ := exists_one_add_matrixHeight_le_conj hn hWc hWe
  have hDr : 0 ≤ D ^ r := Real.rpow_nonneg (by linarith) r
  -- the sets
  set WH : Set (rationalPoints 𝔾) := eG ⁻¹' W with hWH
  have hWHo : IsOpen WH := hWo.preimage (eG).continuous
  have hWHc : IsCompact WH := (eG).toHomeomorph.isCompact_preimage.mpr hWc
  set win := degreeWindow (determinantOrder F n) n 0 with hwin
  have hwinm : MeasurableSet win := (isOpen_degreeWindow_determinantOrder F n 0).measurableSet
  set winH : Set (rationalPoints 𝔾) := eG ⁻¹' win with hwinH
  have hwinHm : MeasurableSet winH := hwinm.preimage (eG).continuous.measurable
  set C : Set (rationalPoints 𝔾) := {y | ∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ * y * k₂ ∈ WH} with hCdef
  have hCo : IsOpen C := by
    have : C = ⋃ k₁ ∈ K, ⋃ k₂ ∈ K, (fun y => k₁ * y * k₂) ⁻¹' WH := by
      ext y
      simp [C]
    rw [this]
    exact isOpen_biUnion fun k₁ _ => isOpen_biUnion fun k₂ _ =>
      hWHo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hCm : MeasurableSet C := hCo.measurableSet
  have hWC : WH ⊆ C := fun y hy => ⟨1, K.one_mem, 1, K.one_mem, by simpa using hy⟩
  have hCl : ∀ k ∈ K, ∀ y, k * y ∈ C ↔ y ∈ C := by
    intro k hk y
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      exact ⟨k₁ * k, K.mul_mem hk₁ hk, k₂, hk₂, by simpa only [mul_assoc] using h⟩
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      exact ⟨k₁ * k⁻¹, K.mul_mem hk₁ (K.inv_mem hk), k₂, hk₂,
        by simpa only [mul_assoc, inv_mul_cancel_left] using h⟩
  have hCr : ∀ k ∈ K, ∀ y, y * k ∈ C ↔ y ∈ C := by
    intro k hk y
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      exact ⟨k₁, hk₁, k * k₂, K.mul_mem hk hk₂, by simpa only [mul_assoc] using h⟩
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      exact ⟨k₁, hk₁, k⁻¹ * k₂, K.mul_mem (K.inv_mem hk) hk₂,
        by simpa only [mul_assoc, mul_inv_cancel_left] using h⟩
  set C' : Set (rationalPoints 𝔾) :=
    (fun p : rationalPoints 𝔾 × rationalPoints 𝔾 × rationalPoints 𝔾 =>
      p.1⁻¹ * p.2.1 * p.2.2⁻¹) ''
      ((K : Set (rationalPoints 𝔾)) ×ˢ (WH ×ˢ (K : Set (rationalPoints 𝔾)))) with hC'def
  have hC'c : IsCompact C' :=
    (hKc.prod (hWHc.prod hKc)).image ((continuous_fst.inv.mul
      (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd).inv)
  have hCC' : C ⊆ C' := by
    rintro y ⟨k₁, hk₁, k₂, hk₂, h⟩
    refine ⟨(k₁, k₁ * y * k₂, k₂), ⟨hk₁, h, hk₂⟩, ?_⟩
    show k₁⁻¹ * (k₁ * y * k₂) * k₂⁻¹ = y
    group
  set M := ∫⁻ y in C, ENNReal.ofReal (Ξ y) ∂m with hMdef
  have hM : M ≠ ⊤ := ((lintegral_mono_set hCC').trans_lt
    (hΞc.continuousOn.integrableOn_compact hC'c).lintegral_lt_top).ne
  -- the spherical average over `C`
  have hinner : ∀ h : rationalPoints 𝔾,
      ∫⁻ y in C, ENNReal.ofReal (Ξ (h * y * h⁻¹) * S h) ∂m =
        M * ENNReal.ofReal (Ξ h ^ 2 * S h) := by
    intro h
    have hsplit : ∀ y, ENNReal.ofReal (Ξ (h * y * h⁻¹) * S h) =
        ENNReal.ofReal (Ξ (h * y * h⁻¹)) * ENNReal.ofReal (S h) := fun y =>
      ENNReal.ofReal_mul (hΞ0 _)
    simp_rw [hsplit]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_ofReal_mul_mul_eq m hΞc hΞ0 hsph hCm hCl hCr, hinv,
      ENNReal.ofReal_mul (by positivity : 0 ≤ Ξ h ^ 2), sq]
    ring
  -- the pointwise bound on the integrand
  have hpt : ∀ y ∈ WH, ∀ h ∈ winH,
      minorSphericalWeight F n (eG h * eG y * (eG h)⁻¹) *
        (1 + matrixHeight F n (eG h * eG y * (eG h)⁻¹)) ^ (-r) ≤
      D ^ r * (Ξ (h * y * h⁻¹) * S h) := by
    intro y hy h hh
    have h1 : minorSphericalWeight F n (eG h * eG y * (eG h)⁻¹) ≤ Ξ (h * y * h⁻¹) := by
      have := minorSphericalWeight_le_rationalXi ν hν hKo hKc hPK hK (h * y * h⁻¹)
      simpa only [map_mul, map_inv] using this
    have h2 : (1 + matrixHeight F n (eG h * eG y * (eG h)⁻¹)) ^ (-r) ≤ D ^ r * S h := by
      show _ ≤ D ^ r * (1 + σ h) ^ (-r)
      rw [← hσe h]
      exact rpow_neg_le_mul_rpow_neg_of_le_mul (by linarith [matrixHeight_nonneg (eG h)])
        (by linarith) hr (hD (eG h) (eG y) hh hy)
    have h0 : 0 ≤ (1 + matrixHeight F n (eG h * eG y * (eG h)⁻¹)) ^ (-r) :=
      Real.rpow_nonneg (by linarith [matrixHeight_nonneg (eG h * eG y * (eG h)⁻¹)]) _
    calc _ ≤ Ξ (h * y * h⁻¹) * (D ^ r * S h) := mul_le_mul h1 h2 h0 (hΞ0 _)
      _ = D ^ r * (Ξ (h * y * h⁻¹) * S h) := by ring
  -- the orbital integral at `x`
  let I : GeneralLinear n F → ℝ≥0∞ := fun x => ∫⁻ q, ENNReal.ofReal
    (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
      (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r))
      ∂windowMeasure F n (m.map eG)
  have hI : ∀ y ∈ WH, I (eG y) ≤
      ENNReal.ofReal (D ^ r) * ∫⁻ h in winH, ENNReal.ofReal (Ξ (h * y * h⁻¹) * S h) ∂m := by
    intro y hy
    refine (lintegral_windowMeasure_conj_le (m.map eG)
      (fun z => ENNReal.ofReal (minorSphericalWeight F n z * (1 + matrixHeight F n z) ^ (-r)))
      (eG y)).trans ?_
    have heGm : Measurable (eG : rationalPoints 𝔾 → GeneralLinear n F) :=
      (eG).continuous.measurable
    have hrm : (m.map eG).restrict (degreeWindow (determinantOrder F n) n 0) =
        (m.restrict winH).map eG := Measure.restrict_map heGm hwinm
    rw [hrm]
    refine (lintegral_map_le _ heGm.aemeasurable).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem hwinHm fun h hh => ?_)
    rw [← ENNReal.ofReal_mul hDr]
    exact ENNReal.ofReal_le_ofReal (by simpa only [map_inv] using hpt y hy h hh)
  have hmeas : AEMeasurable (Function.uncurry fun (y h : rationalPoints 𝔾) =>
      ENNReal.ofReal (Ξ (h * y * h⁻¹) * S h)) ((m.restrict WH).prod (m.restrict winH)) :=
    (ENNReal.continuous_ofReal.comp ((hΞc.comp ((continuous_snd.mul continuous_fst).mul
      continuous_snd.inv)).mul (hSc.comp continuous_snd))).measurable.aemeasurable
  have hbound : ∫⁻ y in WH, I (eG y) ∂m < ⊤ := by
    calc ∫⁻ y in WH, I (eG y) ∂m
        ≤ ∫⁻ y in WH, ENNReal.ofReal (D ^ r) *
            ∫⁻ h in winH, ENNReal.ofReal (Ξ (h * y * h⁻¹) * S h) ∂m ∂m :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hWHo.measurableSet hI)
      _ = ENNReal.ofReal (D ^ r) *
            ∫⁻ h in winH, ∫⁻ y in WH, ENNReal.ofReal (Ξ (h * y * h⁻¹) * S h) ∂m ∂m := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas]
      _ ≤ ENNReal.ofReal (D ^ r) * ∫⁻ h in winH, M * ENNReal.ofReal (Ξ h ^ 2 * S h) ∂m := by
          gcongr with h
          rw [← hinner h]
          exact lintegral_mono_set hWC
      _ ≤ ENNReal.ofReal (D ^ r) * (M * ∫⁻ h, ENNReal.ofReal (Ξ h ^ 2 * S h) ∂m) := by
          rw [lintegral_const_mul' _ _ hM]
          gcongr
          exact Measure.restrict_le_self
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hM.lt_top hL2)
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hWne
  have hpos : m WH ≠ 0 :=
    hWHo.measure_ne_zero m ⟨(eG).symm x₀, by
      rw [hWH, Set.mem_preimage, (eG).apply_symm_apply]
      exact hx₀⟩
  have htop : ∫⁻ y in WH, I (eG y) ∂m = ⊤ := by
    rw [setLIntegral_congr_fun hWHo.measurableSet (g := fun _ => ⊤)
      (fun y hy => hcon (eG y) hy), setLIntegral_const, ENNReal.top_mul hpos]
  exact hbound.ne htop

end Core

/-- **Harish-Chandra's convergence near a regular elliptic element** (Clozel 1991, §2;
Silberger 1979, §4.7), in the form of `EllipticSchwartzOrbitalNearbyFinitenessStatement`. -/
theorem ellipticSchwartzOrbitalNearbyFiniteness :
    EllipticSchwartzOrbitalNearbyFinitenessStatement.{u} := by
  intro F _ _ _ _ _ n hn
  dsimp only
  intro m _ g₀ hg₀
  let _ := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  let i := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
  let e := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
  have hX : IsConnectedReductive X := isConnectedReductive_generalLinear F (Fin n)
  have : IsAffineHom X.X.hom := hX.isAffineHom
  have : Smooth X.X.hom := hX.smooth
  have hi : IsMaximalSplitTorus i :=
    GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  have hanti := GL.upperCocharacter_strictAnti F n
  have hν : IsGenericCocharacter i (GL.upperCocharacter F n) := GL.upperCocharacter_generic F n
  obtain ⟨K, hK, hKc, -, -, hBasis, hCartan, -⟩ :=
    generalLinearPacketCompact F n (GL.upperCocharacter F n) hanti
  have hPK : IsIwasawaPair (standardParabolicPoints i (GL.upperCocharacter F n) ∅)
      K.toSubgroup :=
    hK.symm ▸ (generalLinearIntegralCompact F n (GL.upperCocharacter F n) hanti).2.1
  let mH : Measure (rationalPoints X) := Measure.haar
  have : mH.IsMulRightInvariant := ⟨fun g => by
    rw [ModularCompactAverage.map_mul_right_eq_modularCharacter_smul mH g,
      rationalPoints_modularCharacter_eq_one hX g, one_smul]⟩
  have hρ : IsClosedSubgroup (𝟙 X) := IsClosedSubgroup.of_iso (Iso.refl _)
  obtain ⟨d, hd⟩ := rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F X hX _ i
    hi (GL.upperCocharacter F n) hν K.toSubgroup K.isOpen hKc hBasis hCartan K.toSubgroup
    K.isOpen hKc hPK n (𝟙 X) hρ mH
  have hKint : ∀ k ∈ K.toSubgroup,
      entryNorm F n ((e k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1 :=
    fun k hk => entryNorm_le_one_of_mem_standardIntegralModel k (hK ▸ hk)
  have hinv := rationalXi_inv hX hi hν K.isOpen hKc hPK
  have := windowMeasure_isHaarMeasure F n hn (mH.map e)
  have hm : m = m.haarScalarFactor (windowMeasure F n (mH.map e)) •
      windowMeasure F n (mH.map e) :=
    Measure.isMulLeftInvariant_eq_smul m _
  refine ⟨d, fun U hU hg₀U => ?_⟩
  have hV : IsOpen (U ∩ {g : GeneralLinear n F | IsRegularElliptic g}) :=
    hU.inter (regularEllipticOpen F n)
  have hV1 : (fun g => g₀ * g) ⁻¹' (U ∩ {g : GeneralLinear n F | IsRegularElliptic g}) ∈
      𝓝 (1 : GeneralLinear n F) :=
    (hV.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using ⟨hg₀U, hg₀⟩)
  obtain ⟨L, hLc, hLV⟩ := LocalFieldTopology.generalLinear_compactOpen F n _ hV1
  let W : Set (GeneralLinear n F) := (fun x => g₀⁻¹ * x) ⁻¹' (L : Set (GeneralLinear n F))
  have hWo : IsOpen W := L.isOpen.preimage (continuous_const.mul continuous_id)
  have hWc : IsCompact W := (Homeomorph.mulLeft g₀⁻¹).isCompact_preimage.mpr hLc
  have hWsub : ∀ x ∈ W, x ∈ U ∧ IsRegularElliptic x := fun x hx => by
    have := hLV hx
    simpa using this
  have hWne : W.Nonempty := ⟨g₀, by simp [W]⟩
  obtain ⟨x, hxW, hx⟩ := exists_lintegral_windowMeasure_ne_top hn (GL.upperCocharacter F n)
    hanti K.isOpen hKc hPK hKint hinv mH (Nat.cast_nonneg d) hd hWo hWc hWne
    (fun x hx => (hWsub x hx).2.2)
  refine ⟨x, (hWsub x hxW).1, ?_⟩
  rw [hm, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hx

end Langlands.BaseChange
