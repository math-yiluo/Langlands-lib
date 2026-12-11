import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionCoefficient

/-! # The pieces of the rank-two Whittaker terms at the good places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
  [μ.IsAddHaarMeasure] (ψ : AddChar F ℂ) (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1)

omit [MeasurableSpace F] [BorelSpace F] in
theorem ordShell_neg_one_eq :
    ordShell (-1) = (FML.lattice F (-1) : Set F) \ (FML.lattice F 0 : Set F) := by
  ext x
  simp only [Set.mem_sdiff, SetLike.mem_coe, FML.mem_lattice]
  change FML.ord F x = ((-1 : ℤ) : WithTop ℤ) ↔ _
  generalize FML.ord F x = o
  induction o using WithTop.recTopCoe with
  | top => exact ⟨fun h => absurd h WithTop.top_ne_coe, fun h => absurd le_top h.2⟩
  | coe m =>
    rw [WithTop.coe_eq_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

omit [MeasurableSpace F] [BorelSpace F] in
include hψ0 in
theorem continuous_addChar_neg : Continuous fun x : F => ψ (-x) := by
  refine continuous_of_add_lattice 0 fun x w hw => ?_
  rw [neg_add, AddChar.map_add_eq_mul, hψ0 _ (neg_mem hw), mul_one]

include hψ0 in
/-- **The additive character on the shell of order `-1`.** If `ψ` is trivial on the integers and
nontrivial on the lattice of order `-1`, its integral over the shell of order `-1` is minus the
volume of the integers. -/
theorem setIntegral_ordShell_neg_one_addChar {y₀ : F}
    (hy₀ : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y₀) (hψy₀ : ψ y₀ ≠ 1) :
    ∫ x in ordShell (-1), ψ (-x) ∂μ = -μ.real (FML.lattice F 0 : Set F) := by
  have hc := continuous_addChar_neg ψ hψ0
  have hsub : (FML.lattice F 0 : Set F) ⊆ (FML.lattice F (-1) : Set F) := by
    intro x hx
    exact le_trans (WithTop.coe_le_coe.mpr (by norm_num)) ((FML.mem_lattice F).mp hx)
  have hunion : (FML.lattice F (-1) : Set F) =
      (FML.lattice F 0 : Set F) ∪ ordShell (-1) := by
    rw [ordShell_neg_one_eq, Set.union_sdiff_cancel hsub]
  have hsplit := setIntegral_union (μ := μ) (f := fun x => ψ (-x))
    (Set.disjoint_left.mpr fun x hx hx' => by
      rw [ordShell_neg_one_eq] at hx'
      exact hx'.2 hx)
    (measurableSet_ordShell (-1))
    (hc.continuousOn.integrableOn_compact (isCompact_lattice 0))
    ((hc.continuousOn.integrableOn_compact (isCompact_lattice (-1))).mono_set
      (by rw [ordShell_neg_one_eq]; exact Set.sdiff_subset))
  rw [← hunion] at hsplit
  -- the integral over the lattice of order `-1` vanishes
  have hzero : ∫ x in (FML.lattice F (-1) : Set F), ψ (-x) ∂μ = 0 := by
    set T : Set F := (FML.lattice F (-1) : Set F)
    have hT : MeasurableSet T := (isClosed_lattice (-1)).measurableSet
    have hmem : ∀ x, x + y₀ ∈ T ↔ x ∈ T := by
      intro x
      have hy₀' : y₀ ∈ FML.lattice F (-1) := (FML.mem_lattice F).mpr hy₀
      constructor
      · intro h
        have h' := sub_mem h hy₀'
        rwa [add_sub_cancel_right] at h'
      · intro h
        exact add_mem h hy₀'
    have h1 : ∫ x, T.indicator (fun x => ψ (-x)) (x + y₀) ∂μ =
        ∫ x, T.indicator (fun x => ψ (-x)) x ∂μ :=
      integral_add_right_eq_self _ y₀
    have h2 : (fun x => T.indicator (fun x => ψ (-x)) (x + y₀)) =
        fun x => ψ (-y₀) * T.indicator (fun x => ψ (-x)) x := by
      funext x
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem ((hmem x).mpr hx), Set.indicator_of_mem hx, neg_add,
          AddChar.map_add_eq_mul]
        ring
      · rw [Set.indicator_of_notMem (fun h => hx ((hmem x).mp h)), Set.indicator_of_notMem hx,
          mul_zero]
    rw [h2, integral_const_mul, integral_indicator hT] at h1
    have hne : ψ (-y₀) ≠ 1 := by
      intro h
      apply hψy₀
      rw [AddChar.map_neg_eq_inv, inv_eq_one] at h
      exact h
    have h3 : (ψ (-y₀) - 1) * ∫ x in T, ψ (-x) ∂μ = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)
  have hone : ∫ x in (FML.lattice F 0 : Set F), ψ (-x) ∂μ = μ.real (FML.lattice F 0 : Set F) := by
    rw [setIntegral_congr_fun (isClosed_lattice 0).measurableSet
      (fun x hx => hψ0 (-x) (neg_mem hx)), setIntegral_const, Complex.real_smul, mul_one]
  rw [hzero, hone] at hsplit
  linear_combination -hsplit

end Generic

theorem mem_finitePlaceUnits_of_integral_unit' {K : Type u} [Field K] [NumberField K]
    (v : FinitePlace K) (x : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ)
    (hx : x ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units) :
    x ∈ KTheory.finitePlaceUnits v := by
  let d := Langlands.ClassFieldTheory.Local.discreteLocalValuation
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  have h₁ : d (x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) ≤ 1 := hx.1
  have h₂ : d ((x⁻¹ : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ) :
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion) ≤ 1 := hx.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂
  have hpos : 0 < d (x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) :=
    pos_iff_ne_zero.mpr ((map_ne_zero d).mpr x.ne_zero)
  exact (Valuation.mem_unitGroup_iff (NumberField.HeightOneSpectrum.adicAbv K v).Completion d x).mpr
    (le_antisymm h₁ ((inv_le_one₀ hpos).mp h₂))

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

/-- At a tame finite place the Hilbert pairing is trivial on two integral units. -/
theorem pairing_units_eq_one {v : FinitePlace K}
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) {a b : (placeCompletion K (.inl v))ˣ}
    (ha : a ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units)
    (hb : b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units) :
    WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) a b = 1 := by
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  exact KTheory.finitePlaceSteinbergSymbol_units v hζ hv
    (mem_finitePlaceUnits_of_integral_unit' v b hb) (mem_finitePlaceUnits_of_integral_unit' v a ha)

variable
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

include hcoeff in
/-- **Vanishing in high degree at a good place.** At `v ∉ S` where `X` is a unit, if `g_v` lies
over the diagonal torus as `ζ f_v(c)⁻¹`, the pieces in degrees `k ≥ 2` vanish. -/
theorem localPiece_eq_zero_of_two_le (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S) (hl : lElt t v = 0)
    (ζ : rootsOfUnity n K) (c : Kˣ)
    (hgE : gElt (D₀) P y t γ v =
      inl _ ζ * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹)
    {k : ℤ} (hk : 2 ≤ k) :
    localPiece (D₀) P ψ μ y t γ v k = 0 := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hg : projection _ (gElt (D₀) P y t γ v) =
      diagonalMatrixUnits _ ![(mapPlaceUnit (.inl v) c)⁻¹, mapPlaceUnit (.inl v) c] := by
    rw [hgE]
    exact projection_inl_mul_diagLift_inv _ hn hA _ _
  obtain ⟨y₀, hy₀, hψy₀⟩ := exists_localAddChar_ne_one v ψ hψ hv
  have hkl : -k < lElt t v := by rw [hl]; omega
  have h := setIntegral_ordShell_addChar_eq_zero (μ v) (localAddChar ψ v) hy₀ hψy₀
    (one_ne_zero (α := placeCompletion K (.inl v))) (k := -k) (l := 0)
    (by rw [FML.ord_one]; rfl) (by omega)
    (fun x => P.F (.inl v) (gElt (D₀) P y t γ v * P.w₀ v *
      P.u v (Multiplicative.ofAdd (x * rElt t v))))
    (fun x hx w hw => section_shell_invariant (D₀) S P.L P.hB P.ωStar P.ε P.F P.hε P.hFtorus
      P.hFright P.u P.hu P.w₀ P.hw₀ P.hFunip P.hL hv (P.hw₀L v hv) hg
      (commutator_principalUnit hζ hc ρ hJ s hs hcoeff (P.L.tameAway v hv) hg)
      (ord_rElt t v) hkl hx hw)
  unfold localPiece
  simp only [hv, ite_false]
  unfold shellPiece
  rw [ite_eq_right (by omega), ite_eq_left (by omega), hl, zero_sub]
  simpa only [one_mul] using h

include hcoeff in
/-- **The piece in degree one at a good place.** At `v ∉ S` where `X` is a unit, if
`g_v = ζ f_v(c)⁻¹` with `c` a unit at `v`, the section is constant on the shell of order `-1`, and
the piece in degree one has absolute value at most `q_v^{-σ(φ)} vol(𝒪_v)`. -/
theorem norm_localPiece_one_le (A : ArithData (D₀) P) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S) (hl : lElt t v = 0)
    (ζ : rootsOfUnity n K) (c : Kˣ) (hcv : v.valuation K (c : K) = 1)
    (hgE : gElt (D₀) P y t γ v =
      inl _ ζ * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹) :
    ‖localPiece (D₀) P ψ μ y t γ v 1‖ ≤
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℤ))) ^ A.σφ * vol μ v 0 := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set cu := mapPlaceUnit (.inl v) c with hcu
  have hg : projection _ (gElt (D₀) P y t γ v) = diagonalMatrixUnits _ ![cu⁻¹, cu] := by
    rw [hgE]
    exact projection_inl_mul_diagLift_inv _ hn hA _ _
  have hcord : FML.ord (placeCompletion K (.inl v)) (cu : placeCompletion K (.inl v)) =
      ((0 : ℤ) : WithTop ℤ) := (valuation_eq_one_iff_ord' v).mp hcv
  have hcU : cu ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units :=
    (mem_units_iff_ord' v cu).mpr hcord
  have hr : FML.ord (placeCompletion K (.inl v)) (rElt t v) = ((0 : ℤ) : WithTop ℤ) := by
    rw [ord_rElt, hl]
    rfl
  have hr0 : rElt t v ≠ 0 := by
    intro h
    rw [h, FML.ord_zero] at hr
    exact WithTop.top_ne_coe hr
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : placeCompletion K (.inl v) → ℂ, ∀ x, Φ x =
      P.F (.inl v) (gElt (D₀) P y t γ v * P.w₀ v * P.u v (Multiplicative.ofAdd (x * rElt t v))) :=
    ⟨_, fun _ => rfl⟩
  -- the section on the shell through the Weyl words
  have hW : ∀ x ∈ ordShell (-1 : ℤ), ∃ z : (placeCompletion K (.inl v))ˣ,
      FML.ord (placeCompletion K (.inl v)) (z : placeCompletion K (.inl v)) =
        ((-1 : ℤ) : WithTop ℤ) ∧
      Φ x = P.F (.inl v) (gElt (D₀) P y t γ v *
        (weylWord ((D₀).localCocycle (.inl v)) n (-z⁻¹) * P.w₀ v)) := by
    intro x hx
    have hx' : FML.ord (placeCompletion K (.inl v)) x = ((-1 : ℤ) : WithTop ℤ) := hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_ordShell hx
    have hzo : FML.ord (placeCompletion K (.inl v))
        ((Units.mk0 (x * rElt t v) (mul_ne_zero hx0 hr0) : (placeCompletion K (.inl v))ˣ) :
          placeCompletion K (.inl v)) = ((-1 : ℤ) : WithTop ℤ) := by
      rw [Units.val_mk0, FML.ord_mul, hx', hr]
      rfl
    refine ⟨Units.mk0 (x * rElt t v) (mul_ne_zero hx0 hr0), hzo, ?_⟩
    have hz : (((Units.mk0 (x * rElt t v) (mul_ne_zero hx0 hr0))⁻¹ :
        (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
          kpNumberFieldIntegralRings (.inl v) := by
      refine (mem_integralRing_iff_ord' v _).mpr ?_
      rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hzo]
      exact WithTop.coe_le_coe.mpr (by norm_num)
    have h := section_weyl_upper_of_nonintegral (D₀) S P.L P.F P.hFright P.u P.hu P.w₀ P.hw₀
      P.hFunip hv hg (Units.mk0 (x * rElt t v) (mul_ne_zero hx0 hr0)) hz
    rw [Units.val_mk0] at h
    rw [hΦ]
    exact h
  -- the reference point of the shell
  set x₁ : placeCompletion K (.inl v) := (LocalField.uniformizer (placeCompletion K (.inl v)))⁻¹
  have hx₁ : x₁ ∈ ordShell (-1 : ℤ) := by
    change FML.ord _ x₁ = _
    rw [(FML.ord _).map_inv, LocalField.ord_uniformizer]
    rfl
  obtain ⟨z₁, hz₁o, hΦz₁⟩ := hW x₁ hx₁
  -- constancy on the shell
  have hconst : ∀ x ∈ ordShell (-1 : ℤ), Φ x = Φ x₁ := by
    intro x hx
    obtain ⟨z, hzo, hΦz⟩ := hW x hx
    set b := z₁⁻¹ * z with hbdef
    have hb : b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units := by
      refine (mem_units_iff_ord' v b).mpr ?_
      rw [hbdef, Units.val_mul, FML.ord_mul, Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hz₁o,
        hzo]
      rfl
    have hzb : z = z₁ * b := by rw [hbdef, mul_inv_cancel_left]
    have hcomm := commutator_diag_unit hζ hc ρ hJ s hs hcoeff (.inl v) hg b
    have hH : WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) b cu = 1 :=
      pairing_units_eq_one hζ (P.L.tameAway v hv) hb hcU
    have hshift := section_weyl_shift (D₀) S P.L P.hB P.ωStar P.ε P.F P.hε P.hFtorus P.hFright
      P.u P.hu P.w₀ P.hw₀ P.hL hv (P.hw₀L v hv) (m := gElt (D₀) P y t γ v) z₁ hb (ζ := 1)
      (by rw [hcomm]; simp [hH])
    rw [hΦz, hΦz₁, hzb, hshift, map_one, Units.val_one, one_mul]
  obtain ⟨y₀, hy₀, hψy₀⟩ := exists_localAddChar_ne_one v ψ hψ hv
  have hψ0 : ∀ z ∈ FML.lattice (placeCompletion K (.inl v)) 0, localAddChar ψ v z = 1 :=
    fun z hz => localAddChar_eq_one v ψ hψ hv hz
  have key : localPiece (D₀) P ψ μ y t γ v 1 =
      Φ x₁ * -((μ v).real (FML.lattice (placeCompletion K (.inl v)) 0 : Set _) : ℂ) := by
    unfold localPiece
    simp only [hv, ite_false]
    unfold shellPiece
    rw [ite_eq_right one_ne_zero, ite_eq_left one_pos, hl, zero_sub,
      ← setIntegral_ordShell_neg_one_addChar (μ v) (localAddChar ψ v) hψ0 hy₀ hψy₀,
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_ordShell _) fun x hx => ?_
    rw [← hΦ, hconst x hx, mul_comm]
  have hbound : ‖Φ x₁‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℤ))) ^ A.σφ := by
    rw [hΦz₁, hgE]
    have h := norm_section_weyl_le hζ hc ρ hJ s hs hcoeff S P.L P.hB P.ωStar P.ε P.F P.hε
      P.hFtorus P.hFright P.u P.hu P.w₀ P.hw₀ P.hL P.hεinj P.hF1 A.hle A.hext A.hχ A.φ A.hφ A.hσ hv
      (P.hw₀L v hv) ζ cu hcord 1 z₁ (by rw [hz₁o]; rfl)
    simpa using h
  rw [key, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right hbound measureReal_nonneg

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
