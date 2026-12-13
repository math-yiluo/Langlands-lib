import Langlands.BaseChange.CyclicSphericalJacquetTensor

/-! # The surviving Jacquet term of the spherical compact trace -/
noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicSpherical

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace CyclicSteinbergRectangularParameters
open Correspondence JacquetLanglands RankinSelberg RotationCosetTables TwistedVanDijk
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

set_option hygiene false in
local notation "ζ" => Circle.toUnits (κ ϖ)

open CyclicJacquetTableRefinement

variable {π : 𝒪[K]} (hπ : Irreducible π) {m r d k : ℕ} (h : m + 1 = r * (d + 1))
  (hr : 0 < r) (κ : Kˣ →* Circle) {s : Fin k → ℕ} (hs : ∑ i, (s i + 1) = m + 1)

set_option hygiene false in
local notation "B" => succBlockShape s hs

set_option hygiene false in
local notation "ρ" => inducedSteinberg.{u,v} F h ζ

set_option hygiene false in
local notation "D" C => kappaNormalizedJacquetEnd C hA

set_option hygiene false in
local notation "L" => (rotationParahoric hπ (columnShape h hr)).toSubgroup

open Classical ParabolicConstantTerm

/-- The tensor formula for a distribution on a block Levi, including the obtuse cutoff. -/
def HasTensorFormula (d r : ℕ) (W : Distribution ((B).Levi K)) : Prop :=
  ∀ (f : ∀ i, SphericalHeckeAlgebra F (s i)) (a : Fin k → ℤ),
    (∀ i x, matrixDeterminantOrder F (s i) x ≠ a i → f i x = 0) →
    W (SchwartzBruhat.piTensor fun i => (f i).val) =
      if a ∈ compactJacquetObtuseOrders B ∧ (∀ i, s i + 1 = r) then
        ∏ i, (((((T).residueCardinality : ℝ) ^ (-a i)) ^
          (balancedTargetExponent (C := B) (d + 1) r i) : ℝ) : ℂ) * rowEval F (s i) (f i)
      else 0

theorem exists_succShape {n : ℕ} (C : BlockShape (n + 1)) :
    ∃ (l : ℕ) (t : Fin l → ℕ) (ht : ∑ i, (t i + 1) = n + 1), succBlockShape t ht = C := by
  let t (i : Fin C.length) := C.size i - 1
  have ht (i : Fin C.length) : t i + 1 = C.size i := Nat.sub_add_cancel (C.positive i)
  exact ⟨C.length, t, by simp only [ht, C.sum_eq], BlockShape.ext_of_size rfl ht⟩

variable {l : ℕ} (hl : l + 1 = r) (hs₀ : ∑ _ : Fin (d + 1), (l + 1) = m + 1)

set_option hygiene false in
local notation "C₀" => succBlockShape (fun _ : Fin (d + 1) => l) hs₀

include h hl in
private theorem unique_shape (hall : ∀ i, s i + 1 = r) : (B) = C₀ := by
  have he : k * r = (d + 1) * r := by
    rw [← Nat.mul_comm r (d+1), ← h, ← hs]
    simp [hall]
  have hr' : 0 < r := hl ▸ Nat.succ_pos l
  have hk := Nat.eq_of_mul_eq_mul_right hr' he
  subst k
  exact BlockShape.ext_of_size rfl fun i => (hall i).trans hl.symm

set_option maxHeartbeats 3500000 in
include h hl in
private theorem collapse (W : ∀ C : BlockShape (m + 1), Distribution (C.Levi K))
    (ht : ∀ {k} (s : Fin k → ℕ) (hs : ∑ i, (s i + 1) = m + 1),
      HasTensorFormula F hs d r (W (succBlockShape s hs)))
    (φ : SphericalHeckeAlgebra F m) :
    (∑' C : BlockShape (m + 1), (-1 : ℂ) ^ C.cuts.card *
      W C (normalizedParabolicConstantTerm K C φ.val)) =
      (-1 : ℂ) ^ d * W C₀ (normalizedParabolicConstantTerm K C₀ φ.val) := by
  rw [tsum_eq_single C₀, BlockShape.cuts_card]
  · rfl
  intro C hC
  obtain ⟨k, s, hs, rfl⟩ := exists_succShape C
  have hno : ¬ ∀ i, s i + 1 = r := fun hv => hC (unique_shape h hs hl hs₀ hv)
  apply mul_eq_zero_of_right
  obtain ⟨b, hb⟩ := (unramifiedInductionHeckeHom p F F 1 m m (by simp)).exists
  refine transferConstantTerm F F hs hs Nat.one_pos (fun _ => by simp) hb (W B) 0 ?_ φ
  intro c hc f a hf
  exact (ht s hs f a hf).trans (ite_eq_right (fun q => hno q.2))

theorem trivial_on_compact
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    {n : ℕ} (g : GeneralLinear n K) (hg : g ∈ standardMaximalCompact K n) :
    κ (determinant g) = 1 := by
  have hdet := (T).determinantNorm_eq_one_of_mem_compact n
    (standardMaximalCompact K n) (isCompact_standardMaximalCompact K n) g hg
  have ho : (T).ord (determinant g : K) = 0 :=
    (ord_eq_zero_iff_mem_ker_normalizedAbsUnits (determinant g)).mpr hdet
  exact (hker _).mpr (ho.symm ▸ dvd_zero _)

theorem constantTerm_eq (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) (C : BlockShape (m + 1))
    (f : SchwartzBruhat (GeneralLinear (m + 1) K)) :
    kappaParabolicConstantTerm K C κ hκ f = normalizedParabolicConstantTerm K C f := by
  apply schwartzBruhat_ext
  intro x
  rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  rw [trivial_on_compact F κ hker k.val k.property, Circle.coe_one, one_mul]

variable [MeasurableSpace K] [BorelSpace K] (μF : Measure K) [μF.IsAddHaarMeasure]
  (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hρ : IsAdmissible ρ)

set_option maxHeartbeats 5000000 in
private theorem cyclicSlice_irreducible (hr : 0 < r) (μF : Measure K) [μF.IsAddHaarMeasure]
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) :
    (ρ).IsIrreducible := by
  have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
  have hord : FML.ord K (ϖ : K) = 1 := by
    change FML.ord K (π : K) = 1
    rw [FML.ord_of_ne_zero K (coe_uniformizer_ne_zero hπ)]
    exact_mod_cast ho
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one (π := ϖ) hord
  have hq : IsResidueCardinality (F := K) (Nat.card (T).ResidueField) := rfl
  have hκ (a : Kˣ) (ha : valuation K (a : K) = 1) : κ a = 1 := by
    apply (hker a).mpr
    have ha' : (T).ord (a : K) = 0 := (ord_eq_zero_iff_valuation_eq_one a).mpr ha
    rw [ha']
    exact dvd_zero _
  have hprim := (kappaUniformizerParameter F ϖ ho r hr κ hker).2.2.2
  exact (centeredCyclicSteinbergProperties.{u, v} F h (Nat.succ_pos d) hr
    hπ hϖ (by exact_mod_cast hord) hq κ hκ hprim μF hμF).1

attribute [local instance] jacquetHaar

set_option maxHeartbeats 900000 in
omit [MeasurableSpace K] [BorelSpace K] in
include h hl in
private theorem compactEvaluationOfJacquet {V : Type v} [AddCommGroup V] [Module ℂ V]
    (P : Representation ℂ (GeneralLinear (m + 1) K) V) (hp : IsAdmissible P)
    (hirr : P.IsIrreducible) (U : Module.End ℂ V) (hu : IsKappaIntertwiner κ P U)
    (hκ : Continuous κ) (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (ht : ∀ {k} (s : Fin k → ℕ) (hs : ∑ i, (s i + 1) = m + 1)
      (hj : IsAdmissible ((T).normalizedJacquet B P)),
      IsFiniteLength (_root_.MonoidAlgebra ℂ ((B).Levi K)) ((T).normalizedJacquet B P).asModule →
      HasTensorFormula F hs d r
        ((twistedDistribution (orbitalDescentLeviHaar K B) ((T).normalizedJacquet B P) hj
          (kappaNormalizedJacquetEnd B hu)).comp
          (SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet B)))) :
    ∃ W : Distribution ((C₀).Levi K), HasTensorFormula F hs₀ d r W ∧
      ∀ φ : SphericalHeckeAlgebra F m,
        twistedDistribution (sphericalHaar F m) P hp U
          (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m) φ.val) =
          (-1 : ℂ) ^ d * W (normalizedParabolicConstantTerm K C₀ φ.val) := by
  let : CharZero K := Algebra.charZero_of_charZero (Padic p) K
  let J (C : BlockShape (m + 1)) := (T).normalizedJacquet C P
  let hJ (C : BlockShape (m + 1)) : IsAdmissible (J C) :=
    FiniteLengthAssembly.isAdmissible_normalizedJacquet T C P hp
  have hfg := Parabolic.IrreducibleOppositeJacquetFiniteLength.finite_asModule_of_irreducible P hirr
  have hfin (C : BlockShape (m + 1)) :
      IsFiniteLength (_root_.MonoidAlgebra ℂ (C.Levi K)) (J C).asModule :=
    Parabolic.normalizedJacquetFiniteLength T C P hp hfg
  have hD (C : BlockShape (m + 1)) : ∃ Θ : C.Levi K → ℂ,
      IsTwistedCharacterFunction (J C) (hJ C) (kappaNormalizedJacquetEnd C hu) Θ := by
    obtain ⟨Θ, hΘ, _⟩ := kappaLeviCharacterFiniteLength K (m + 1) (Nat.succ_pos m) C κ
      (J C) (hJ C) (hfin C) (kappaNormalizedJacquetEnd C hu)
      (kappaNormalizedJacquetEnd_covariance C hu ((T).leviModulus C))
    exact ⟨Θ, hΘ⟩
  choose Θ hΘ using hD
  let W (C : BlockShape (m + 1)) : Distribution (C.Levi K) :=
    (twistedDistribution (orbitalDescentLeviHaar K C) (J C) (hJ C) (kappaNormalizedJacquetEnd C hu)).comp
      (SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet C))
  have hW {k} (s : Fin k → ℕ) (hs : ∑ i, (s i + 1) = m + 1) :
      HasTensorFormula F hs d r (W B) := ht s hs (hJ B) (hfin B)
  refine ⟨W C₀, hW _ hs₀, fun φ => ?_⟩
  refine (compactJacquetTraceFormula F P hp κ hκ U hu hJ Θ hΘ hfin
    (sphericalHaar F m) (spherical_mass F m) φ.val).trans ?_
  refine Eq.trans ?_ (collapse F h hl hs₀ W hW φ)
  apply tsum_congr
  intro C
  exact congrArg (fun ψ => (-1 : ℂ) ^ C.cuts.card * W C ψ)
    (constantTerm_eq F κ hκ hker C φ.val)

set_option maxHeartbeats 900000 in
include hA hρ hl in
theorem compactEvaluation (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hfix : ∀ x ∈ fixedVectors ρ L, A x = x) :
    ∃ W : Distribution ((C₀).Levi K), HasTensorFormula F hs₀ d r W ∧
      ∀ φ : SphericalHeckeAlgebra F m,
        twistedDistribution (sphericalHaar F m) ρ hρ A
          (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m) φ.val) =
          (-1 : ℂ) ^ d * W (normalizedParabolicConstantTerm K C₀ φ.val) := by
  have hirr := cyclicSlice_irreducible.{u, v} F hπ h κ hr μF hμF hker
  refine compactEvaluationOfJacquet F h κ hl hs₀ ρ hρ hirr A hA hκ hker ?_
  intro k s hs hj hfin f a hf
  exact jacquetTensor.{u,v} F hπ h hr κ hs μF A hA hρ hμF hker hfix hj hfin f a hf

end Langlands.BaseChange.CyclicSpherical

set_option maxHeartbeats 150000

namespace Langlands.BaseChange.CyclicSpherical

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open Correspondence JacquetLanglands RankinSelberg RotationCosetTables TwistedVanDijk
universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
variable (E : PadicField.{v} p) {m r d l : ℕ} (h : m + 1 = r * (d + 1))
  (hr : 0 < r) (hl : l + 1 = r) (hs₀ : ∑ _ : Fin (d + 1), (l + 1) = m + 1)
  (hs₁ : ∑ _ : Fin (d + 1), (0 + 1 : ℕ) = d + 1)

open Classical ParabolicConstantTerm CyclicJacquetTableRefinement

set_option hygiene false in
local notation "C₀" => succBlockShape (fun _ : Fin (d + 1) => l) hs₀

set_option hygiene false in
local notation "C₁" => succBlockShape (fun _ : Fin (d + 1) => 0) hs₁

include h hr hl in
private theorem obtuse_iff (k : Fin (d + 1) → ℤ) :
    (fun i => (r : ℤ) * k i) ∈ compactJacquetObtuseOrders C₀ ↔
      k ∈ compactJacquetObtuseOrders C₁ := by
  let S := C₀
  let B := C₁
  have hq : (0 : ℚ) < r := by exact_mod_cast hr
  have hmean : compactJacquetSlopeMean S (fun i => (r : ℤ) * k i) =
      compactJacquetSlopeMean B k := by
    change (∑ i : Fin (d + 1), (((r : ℤ) * k i : ℤ) : ℚ)) / ((m + 1 : ℕ) : ℚ) =
      (∑ i : Fin (d + 1), (k i : ℚ)) / ((d + 1 : ℕ) : ℚ)
    rw [h]
    simp only [Int.cast_mul, Int.cast_natCast, ← Finset.mul_sum, Nat.cast_mul,
      mul_div_mul_left _ _ hq.ne']
  have hterm (i : Fin (d + 1)) :
      (S.size i : ℚ) * compactJacquetCenteredSlope S (fun j => (r : ℤ) * k j) i =
        (r : ℚ) * ((B.size i : ℚ) * compactJacquetCenteredSlope B k i) := by
    rw [blockSize_mul_compactJacquetCenteredSlope, blockSize_mul_compactJacquetCenteredSlope,
      hmean, show S.size i = r from hl, show B.size i = 1 from rfl]
    push_cast
    ring
  have hp (j : ℕ) :
      slopePartialSum (fun i : Fin B.length =>
        (S.size i : ℚ) * compactJacquetCenteredSlope S (fun l => (r : ℤ) * k l) i) j =
      (r : ℚ) * slopePartialSum (fun i =>
        (B.size i : ℚ) * compactJacquetCenteredSlope B k i) j := by
    unfold slopePartialSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hp' (j : ℕ) :
      (0 < slopePartialSum (fun i : Fin B.length =>
        (S.size i : ℚ) * compactJacquetCenteredSlope S (fun l => (r : ℤ) * k l) i) j) ↔
      0 < slopePartialSum (fun i => (B.size i : ℚ) * compactJacquetCenteredSlope B k i) j := by
    rw [hp, mul_pos_iff_of_pos_left hq]
  exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => hp' j

include hl hr in
private theorem shifts_eq (i : Fin (d + 1)) :
    balancedTargetExponent (C := C₀) (d + 1) r i =
      balancedTargetExponent (C := C₁) (d + 1) 1 i := by
  have he (j : Fin (d+1)) : (C₀).size j / r = (C₁).size j / 1 := by
    change (l + 1) / r = 1 / 1
    rw [hl, Nat.div_self hr]
  unfold balancedTargetExponent balancedTargetPrefix
  rw [he]
  congr 1
  exact Finset.sum_congr rfl fun j _ => he j


set_option maxHeartbeats 200000 in
include h hr hl in
theorem transferSurvivor
    (hq : E.canonicalTopologicalData.residueCardinality =
      F.canonicalTopologicalData.residueCardinality ^ r)
    {b : SphericalHeckeAlgebra F m →ₐ[ℂ] SphericalHeckeAlgebra E d}
    (hb : IsUnramifiedInductionHeckeHom F E r m d b)
    {DF : Distribution ((C₀).Levi F.Carrier)} {DE : Distribution ((C₁).Levi E.Carrier)}
    (hF : HasTensorFormula F hs₀ d r DF) (hE : HasTensorFormula E hs₁ d 1 DE)
    (φ : SphericalHeckeAlgebra F m) :
    DF (normalizedParabolicConstantTerm F.Carrier C₀ φ.val) =
      DE (normalizedParabolicConstantTerm E.Carrier C₁ (b φ).val) := by
  have hs : l + 1 = (0 + 1) * r := by simpa using hl
  refine transferConstantTerm F E hs₀ hs₁ hr (fun _ => hs) hb DF DE ?_ φ
  intro c hc f a hf
  rw [hF f a hf]
  have hz (i : Fin (d + 1)) := (hc i).eq_zero_off_determinantOrder hs (a i) (f i) (hf i)
  by_cases ha : ∀ i, (r : ℤ) ∣ a i
  · choose k hk using ha
    have hk' : a = fun i => (r : ℤ) * k i := funext hk
    have hg (i : Fin (d + 1)) (x : GeneralLinear 1 E.Carrier)
        (hx : matrixDeterminantOrder E 0 x ≠ k i) : c i (f i) x = 0 := by
      apply hz i x
      rw [hk i]
      exact fun he => hx (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0) he)
    rw [hE _ k hg, hk']
    simp only [obtuse_iff h hr hl hs₀ hs₁ k, hl, forall_const, and_true, zero_add]
    split
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [rowEval_transfer F E hl (hc i), shifts_eq hr hl hs₀ hs₁ i,
        hq, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, mul_neg]
    · rfl
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    have he : c i (f i) = 0 := by
      apply Hecke.HeckeAlgebra.Corner.ext'
      intro x
      exact hz i x fun he => hi ⟨_, he.symm⟩
    have het : SchwartzBruhat.piTensor (fun j => (c j (f j)).val) = 0 := by
      apply piTensor_eq_zero _ i
      rw [he]
      rfl
    refine Eq.trans ?_ ((congrArg DE het).trans (map_zero DE)).symm
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [rowEval_transfer F E hl (hc i), he, map_zero, mul_zero]
    · rfl

include h hr in
theorem transferSlice
    {b : SphericalHeckeAlgebra F m →ₐ[ℂ] SphericalHeckeAlgebra E d}
    (hb : IsUnramifiedInductionHeckeHom F E r m d b)
    (φ : SphericalHeckeAlgebra F m) (t : ℤ) :
    b (sphericalDeterminantSlice F m φ (r * t)) = sphericalDeterminantSlice E d (b φ) t := by
  have hn : m + 1 = (d + 1) * r := h.trans (Nat.mul_comm _ _)
  have hz (a : ℤ) := hb.eq_zero_off_determinantOrder hn a
    (sphericalDeterminantSlice F m φ a) (fun g hg => by rw [sphericalDeterminantSlice_apply, ite_eq_right hg])
  apply Hecke.HeckeAlgebra.Corner.ext'
  intro x
  rw [sphericalDeterminantSlice_apply]
  split
  next hx =>
    obtain ⟨S, hS⟩ := sphericalDeterminantSlices p F m φ
    let ev := Hecke.HeckeAlgebra.Corner.evalLinear (sphericalOpenSubgroup E d)
      (sphericalOpenSubgroup_isCompact E d) (sphericalHaar E d) x
    change _ = ev (b φ)
    conv_rhs => rw [hS, map_sum, map_sum]
    symm
    apply Finset.sum_eq_single (r * t)
    · intro a _ ha
      exact hz a x (by rw [hx]; exact Ne.symm ha)
    · intro ha
      have he : sphericalDeterminantSlice F m φ (r * t) = 0 := by
        apply Hecke.HeckeAlgebra.Corner.ext'
        intro y
        rw [sphericalDeterminantSlice_apply]
        split
        next hy =>
          let evF := Hecke.HeckeAlgebra.Corner.evalLinear (sphericalOpenSubgroup F m)
            (sphericalOpenSubgroup_isCompact F m) (sphericalHaar F m) y
          change evF φ = 0
          rw [hS, map_sum]
          refine Finset.sum_eq_zero fun a ha' => ?_
          change sphericalDeterminantSlice F m φ a y = 0
          rw [sphericalDeterminantSlice_apply, hy, ite_eq_right (fun e : (r : ℤ) * t = a => ha (e.symm ▸ ha'))]
        · rfl
      rw [he, map_zero, map_zero]
  next hx =>
    exact hz _ x fun e => hx (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0) e)

theorem slopeSlice (a t : ℤ) (e : ℕ) (he : 0 < e) (c : F.Carrierˣ)
    (hc : F.canonicalTopologicalData.ord (c : F.Carrier) = -a)
    (ht : (e : ℤ) * t = a * (m + 1 : ℤ)) (φ : SphericalHeckeAlgebra F m) :
    compactSlopeCutoff (m + 1) c e φ.val =
      SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m)
        (sphericalDeterminantSlice F m φ t).val := by
  have hs := compactSlopeDeterminantCutoff (F := F.Carrier)
  refine (hs m a t e he c hc ht φ.val).trans ?_
  apply congrArg
  apply Subtype.ext
  funext g
  change determinantOrderCutoff (m + 1) t φ.val g = _
  change ({y | matrixDeterminantOrder F m y = t} : Set _).indicator (fun y => φ y) g = _
  rw [Set.indicator_apply]
  exact (sphericalDeterminantSlice_apply F m φ t g).symm

open CyclicSteinbergRotationTrace CyclicSteinbergColumnTrace CyclicSteinbergRectangularParameters

theorem glHaar_eq (m : ℕ) : glHaar F.Carrier (m + 1) = sphericalHaar F m := by
  unfold glHaar sphericalHaar normalizedCompactOpenHaar
  apply congrArg Measure.haarMeasure
  ext x
  exact (Set.ext_iff.mp (coe_sphericalOpenSubgroup F m) x).symm

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

/-- A column-normalized trace distribution in any positive rank. -/
def CenteredTrace {N n : ℕ} (hN : N = r * n) (hn : 0 < n) (hr : 0 < r)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle)
    (W : Distribution (GeneralLinear N K)) : Prop :=
  let P := centeredSteinbergProduct.{u,v} F hN hn hr (Circle.toUnits (κ ϖ))
  ∃ (hP : IsAdmissible P) (A : Module.End ℂ _), IsKappaIntertwiner κ P A ∧
    (∀ x ∈ fixedVectors P (J0 K (fun a : Fin N => a.val / r)), A x = x) ∧
    W = twistedDistribution (glHaar K N) P hP A

set_option maxHeartbeats 850000 in
include h hr hl in
theorem centeredEvaluation [MeasurableSpace K] [BorelSpace K]
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ F.canonicalTopologicalData.ord (a : K))
    (μF : Measure K) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[K] : Set K) = 1)
    {W : Distribution (GeneralLinear (m + 1) K)}
    (hW : CenteredTrace.{u,v} F h (Nat.succ_pos d) hr hπ κ W) :
    ∃ D : Distribution ((C₀).Levi K), HasTensorFormula F hs₀ d r D ∧
      ∀ φ : SphericalHeckeAlgebra F m,
        W (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m) φ.val) =
          (-1 : ℂ) ^ d * D (normalizedParabolicConstantTerm K C₀ φ.val) := by
  obtain ⟨hP, A, hA, hfix, rfl⟩ := hW
  have hcol : (rotationParahoric hπ (columnShape h hr)).toSubgroup =
      J0 K (fun a : Fin (m + 1) => a.val / r) := by
    change J0 K (blkOf (columnShape h hr)) = _
    exact congrArg (J0 K) (funext fun a =>
      (blkOf_columnShape h hr a).trans (columnNumber_eq_div (finCongr h a)))
  simp only [glHaar_eq F m]
  exact compactEvaluation.{u,v} F hπ h hr κ hl hs₀ μF A hA hP hκ hker hμF
    (by rw [hcol]; exact hfix)

set_option maxHeartbeats 600000 in
include hr in
theorem centeredTransfer [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace E.Carrier] [BorelSpace E.Carrier]
    {π : 𝒪[K]} (hπ : Irreducible π) {πE : 𝒪[E.Carrier]} (hπE : Irreducible πE)
    (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ F.canonicalTopologicalData.ord (a : K))
    (μF : Measure K) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[K] : Set K) = 1)
    (μE : Measure E.Carrier) [μE.IsAddHaarMeasure]
    (hμE : μE.real (𝒪[E.Carrier] : Set E.Carrier) = 1)
    (hq : E.canonicalTopologicalData.residueCardinality =
      F.canonicalTopologicalData.residueCardinality ^ r)
    {e j : ℕ} (he : 0 < e) (hj : 0 < j) (hF : m + 1 = r * (e * j))
    (hE : d + 1 = 1 * (e * j)) (a : ℤ) (c : Kˣ) (cE : E.Carrierˣ)
    (hc : F.canonicalTopologicalData.ord (c : K) = -a)
    (hcE : E.canonicalTopologicalData.ord (cE : E.Carrier) = -a)
    {W : Distribution (GeneralLinear (m + 1) K)}
    {Y : Distribution (GeneralLinear (d + 1) E.Carrier)}
    (hW : CenteredTrace.{u,v} F hF (Nat.mul_pos he hj) hr hπ κ W)
    (hY : CenteredTrace.{v,v} E hE (Nat.mul_pos he hj) Nat.one_pos hπE 1 Y)
    {b : SphericalHeckeAlgebra F m →ₐ[ℂ] SphericalHeckeAlgebra E d}
    (hb : IsUnramifiedInductionHeckeHom F E r m d b) (φ : SphericalHeckeAlgebra F m) :
    W (compactSlopeCutoff (m + 1) c e φ.val) =
      Y (compactSlopeCutoff (d + 1) cE e (b φ).val) := by
  have hd : d + 1 = e * j := by simpa using hE
  have htF : (e : ℤ) * (r * (a * j)) = a * (m + 1 : ℤ) := by
    rw [← Nat.cast_add_one, hF]
    push_cast
    ring
  have htE : (e : ℤ) * (a * j) = a * (d + 1 : ℤ) := by
    rw [← Nat.cast_add_one, hd]
    push_cast
    ring
  have hh : m + 1 = r * (d + 1) := by rw [hd, hF]
  rw [slopeSlice F a _ e he c hc htF, slopeSlice E a _ e he cE hcE htE,
    ← transferSlice F E hh hr hb φ (a * j)]
  have hn := Nat.mul_pos he hj
  change CenteredTrace F hF hn hr hπ κ W at hW
  change CenteredTrace E hE hn Nat.one_pos hπE 1 Y at hY
  generalize e * j = n at hn hd hF hE hW hY
  subst n
  obtain ⟨l, hl⟩ : ∃ l, l + 1 = r := ⟨r - 1, by omega⟩
  have hsF : ∑ _ : Fin (d + 1), (l + 1) = m + 1 := by simp [hl, hh, Nat.mul_comm r]
  have hsE : ∑ _ : Fin (d + 1), (0 + 1 : ℕ) = d + 1 := by simp
  obtain ⟨DF, hDF, htrF⟩ := centeredEvaluation.{u,v} F hh hr hl hsF hπ κ hκ hker μF hμF hW
  obtain ⟨DE, hDE, htrE⟩ := centeredEvaluation.{v,v} E hE Nat.one_pos (l := 0) rfl hsE hπE 1
    continuous_const (fun _ => by simp) μE hμE hY
  rw [htrF, htrE, transferSurvivor F E hh hr hl hsF hsE hq hb hDF hDE]

/-- The trace value factors through a Levi with one centered trace per part. -/
def HasCenteredFactors {s e : ℕ} (α : BlockShape s) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (c : Kˣ)
    (φ : SphericalHeckeAlgebra F m) (t : ℂ) : Prop :=
  ∃ (B : BlockShape (m + 1)) (hL : B.length = α.length)
    (hs : ∀ i, B.size i = r * (e * α.size (finCongr hL i)))
    (D : Distribution (B.Levi K)) (W : ∀ i, Distribution (GeneralLinear (B.size i) K)),
    (∀ i, CenteredTrace.{u,v} F (hs i) (Nat.mul_pos he (α.positive _)) hr hπ κ (W i)) ∧
    (∀ f : ∀ i, SchwartzBruhat (GeneralLinear (B.size i) K),
      D (SchwartzBruhat.piTensor f) = ∏ i, W i (compactSlopeCutoff (B.size i) c e (f i))) ∧
    t = D (normalizedParabolicConstantTerm K B φ.val)

private theorem shapeAtLength {n k : ℕ} (B : BlockShape (n + 1)) (hl : B.length = k) :
    ∃ (s : Fin k → ℕ) (hs : ∑ i, (s i + 1) = n + 1), succBlockShape s hs = B := by
  subst k
  obtain ⟨k, s, hs, rfl⟩ := exists_succShape B
  exact ⟨s, hs, rfl⟩

set_option maxHeartbeats 600000 in
include hr in
theorem transferFactors [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace E.Carrier] [BorelSpace E.Carrier]
    {π : 𝒪[K]} (hπ : Irreducible π) {πE : 𝒪[E.Carrier]} (hπE : Irreducible πE)
    (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ F.canonicalTopologicalData.ord (a : K))
    (μF : Measure K) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[K] : Set K) = 1)
    (μE : Measure E.Carrier) [μE.IsAddHaarMeasure]
    (hμE : μE.real (𝒪[E.Carrier] : Set E.Carrier) = 1)
    (hq : E.canonicalTopologicalData.residueCardinality =
      F.canonicalTopologicalData.residueCardinality ^ r)
    {s e : ℕ} (he : 0 < e) (α : BlockShape s)
    (a : ℤ) (c : Kˣ) (cE : E.Carrierˣ)
    (hc : F.canonicalTopologicalData.ord (c : K) = -a)
    (hcE : E.canonicalTopologicalData.ord (cE : E.Carrier) = -a)
    {b : SphericalHeckeAlgebra F m →ₐ[ℂ] SphericalHeckeAlgebra E d}
    (hb : IsUnramifiedInductionHeckeHom F E r m d b) (φ : SphericalHeckeAlgebra F m)
    {t tE : ℂ} (ht : HasCenteredFactors.{u,v} F α hr he hπ κ c φ t)
    (htE : HasCenteredFactors.{v,v} E α Nat.one_pos he hπE 1 cE (b φ) tE) : t = tE := by
  obtain ⟨B, hL, hsize, DF, W, hW, hDF, rfl⟩ := ht
  obtain ⟨C, hL', hsize', DE, Y, hY, hDE, rfl⟩ := htE
  obtain ⟨x, hx, rfl⟩ := shapeAtLength B hL
  obtain ⟨y, hy, rfl⟩ := shapeAtLength C hL'
  have hx' (i : Fin α.length) : x i + 1 = r * (e * α.size i) := hsize i
  have hy' (i : Fin α.length) : y i + 1 = 1 * (e * α.size i) := hsize' i
  have hs (i : Fin α.length) : x i + 1 = (y i + 1) * r := by
    rw [hx', hy', one_mul, Nat.mul_comm]
  refine transferConstantTerm F E hx hy hr hs hb DF DE ?_ φ
  intro z hz f _ _
  refine (hDF (fun i => (f i).val)).trans (Eq.trans ?_ (hDE (fun i => (z i (f i)).val)).symm)
  refine Finset.prod_congr rfl fun i _ => ?_
  exact centeredTransfer F E hr hπ hπE κ hκ hker μF hμF μE hμE hq he (α.positive i)
    (hx' i) (hy' i) a c cE hc hcE (hW i) (hY i) (hz i) (f i)

end Langlands.BaseChange.CyclicSpherical
