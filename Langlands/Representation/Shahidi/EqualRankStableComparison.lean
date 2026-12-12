import Langlands.Representation.Shahidi.EqualRankExchangeGamma
import Langlands.Representation.Shahidi.EqualRankSwappedTruncation
import Langlands.Representation.Shahidi.EqualRankJacquetTruncations
import Langlands.Representation.Shahidi.EqualRankFourierTruncation
import Langlands.Representation.Shahidi.LeviLocalCoefficient

/-! # The equal-rank stabilized Jacquet comparison on the convergence domain -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet.Padic HarmonicAnalysis MeasureTheory QuotientIntegration
open LocalFactor.PadicAbelian RankinSelberg Whittaker
open scoped NNReal ENNReal _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance fieldMeasurableAdd : MeasurableAdd₂ F.Carrier := ⟨continuous_add.measurable⟩
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "r" => n + 1
local notation "d" => (n + 1 + 1)
local notation "hd" => Nat.succ_pos (n + 1)
local notation "G" => GeneralLinear (n + 1 + 1) F.Carrier
local notation "G₀" => GeneralLinear (n + 1) F.Carrier
local notation "G₂" => GeneralLinear ((n + 1 + 1) + (n + 1 + 1)) F.Carrier
local notation "N" => upperUnipotent (n + 1 + 1) F.Carrier
local notation "N₀" => upperUnipotent (n + 1) F.Carrier
local notation "Q" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1 + 1) F.Carrier)
local notation "Q₀" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier)
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier (n + 1)
local notation "K₀" => Conductor.principalLevelOpenSubgroup F.Carrier n
local notation "U" => upperUnipotent (n + 1 + 1) F.Carrier × upperUnipotent (n + 1 + 1) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) F.Carrier
local notation "B" => jacquetMatrixLattice F d d 0
local notation "q" => PadicField.TopologicalData.residueCardinality T
local notation "z" => Subtype.val (matrixUniformizer F (n + 1))
local notation "abv" => normalizedAbsoluteValue T
local notation "w₀" => blockWeyl (n + 1 + 1) (n + 1 + 1) F.Carrier

private theorem isCompact_unit_lattice : IsCompact (B : Set Mat) :=
  jacquetMatrixLattice_isCompact F d d 0

/-- The additive unit matrix lattice with normalization by its Haar mass. -/
def equalRankJacquetUnitTest (μ : Measure Mat) : SchwartzBruhat Mat :=
  ((μ.real (B : Set Mat) : ℝ) : ℂ)⁻¹ • Hecke.TestFunction.characteristic
    ⟨(isCompact_unit_lattice F n).isClosed, (B).isOpen⟩ (isCompact_unit_lattice F n)

private theorem jacquetUnitTest_zero (μ : Measure Mat) {Y : Mat} (hY : Y ∉ B) :
    equalRankJacquetUnitTest F n μ Y = 0 := by
  change ((μ.real (B : Set Mat) : ℝ) : ℂ)⁻¹ *
    (B : Set Mat).indicator (fun _ => (1 : ℂ)) Y = 0
  rw [Set.indicator_of_notMem hY, mul_zero]

private theorem jacquetUnitTest_integral (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (L : OpenAddSubgroup Mat) (hL : (B) ≤ L) :
    (∫ Y in (L : Set Mat), (equalRankCornerCharacter F (n + 1) ψ).complex (-Y) *
      equalRankJacquetUnitTest F n μ Y ∂μ) = 1 := by
  have hB := isCompact_unit_lattice F n
  have hm := (B).isOpen.measure_pos μ ⟨0, (B).zero_mem⟩
  have hm' : 0 < μ.real (B : Set Mat) := ENNReal.toReal_pos hm.ne' hB.measure_lt_top.ne
  have htriv := ((T).additiveTrivialAt_iff_le_conductor ψ 0).mpr (by rw [hψ])
  have he (Y : Mat) :
      (L : Set Mat).indicator (fun Y => (equalRankCornerCharacter F (n + 1) ψ).complex (-Y) *
        equalRankJacquetUnitTest F n μ Y) Y =
      (B : Set Mat).indicator (fun _ => ((μ.real (B : Set Mat) : ℝ) : ℂ)⁻¹) Y := by
    by_cases hY : Y ∈ B
    · rw [Set.indicator_of_mem (show Y ∈ L from hL hY), Set.indicator_of_mem hY]
      have h := htriv _ ((mem_jacquetMatrixLattice F).mp ((B).neg_mem hY) (Fin.last (n + 1)) 0)
      rw [equalRankCornerCharacter_complex, show ψ.complex ((-Y) (Fin.last (n + 1)) 0) = 1
        from congrArg (fun u : Circle => (u : ℂ)) h, one_mul]
      change ((μ.real (B : Set Mat) : ℝ) : ℂ)⁻¹ *
        (B : Set Mat).indicator (fun _ => (1 : ℂ)) Y = _
      rw [Set.indicator_of_mem hY, mul_one]
    · rw [Set.indicator_of_notMem hY]
      by_cases hY' : Y ∈ L
      · rw [Set.indicator_of_mem hY', jacquetUnitTest_zero F n μ hY, mul_zero]
      · exact Set.indicator_of_notMem hY' _
  rw [← integral_indicator L.isOpen.measurableSet]
  simp_rw [he]
  rw [integral_indicator_const _ (B).isOpen.measurableSet, Complex.real_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm'.ne')]

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1 + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1 + 1) F.Carrier) V₂)

private theorem exchangeKernel_fixed
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (b : InvariantPositiveForm π₂)
    (s : ℂ) (v₁ : V₁) (v₂ w : V₂) {j : ℕ}
    (h₁ : ∀ k ∈ K j, π₁ k v₁ = v₁) (h₂ : ∀ k ∈ K j, π₂ k w = w)
    (k : G) (hk : k ∈ K j) (g : G) :
    equalRankExchangeMellinKernel F r π₁ π₂ s ℓ₁ (b.rightFunctional w) v₁ v₂ (g * k) =
      equalRankExchangeMellinKernel F r π₁ π₂ s ℓ₁ (b.rightFunctional w) v₁ v₂ g := by
  have hdet := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup k
    (equalRankPrincipalLevel_le_integral F r j hk)
  have hpow : (T).determinantComplexPower d s k = 1 := by
    apply Units.ext
    rw [PadicField.TopologicalData.determinantComplexPower_apply, hdet, Units.val_one]
    simp
  have hpair (x : V₂) : b.rightFunctional w (π₂ k⁻¹ x) = b.rightFunctional w x := by
    change b.inner w (π₂ k⁻¹ x) = b.inner w x
    rw [← b.invariant k w (π₂ k⁻¹ x), Representation.self_inv_apply, h₂ _ hk]
  rw [equalRankExchangeMellinKernel, equalRankExchangeMellinKernel, mul_inv_rev]
  simp only [map_mul, Module.End.mul_apply, h₁ _ hk, hpair, hpow, mul_one]

private theorem kirillovInclusion_firstColumn (g : G₀) (i : Fin d) :
    (kirillovInclusion r g).val i 0 = (1 : Mat) i 0 := by
  induction i using Fin.cases with
  | zero => rw [Bruhat.insert_p_p, Matrix.one_apply_eq]
  | succ i =>
    have h := Bruhat.insert_succAbove_p (0 : Fin d) g i
    simpa only [Fin.succAbove_zero, Matrix.one_apply_ne (Fin.succ_ne_zero i)] using h

variable (ν : AdditiveHaarMeasure F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier) (s : ℂ)

local notation "η[" t "]" =>
  equalRankExchangeHaar F t (rectangularMeasure ν (t + 1) (t + 1))
local notation "M" => rectangularMeasure ν d d
local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hd hd s π₁ π₂
local notation "R" => PadicField.TopologicalData.shahidiSource T hd hd s π₁ π₂
local notation "ρ" => pairRepresentation hd hd π₁ π₂

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 3800 in
set_option linter.overlappingInstances false in
/-- On the common convergence domain, the scalar of the actual stabilized
Jacquet equation compares to gamma by the fixed quotient mass factor. -/
theorem equalRankStableCoefficient_mul_mass
    (hψ : (T).additiveConductor ψ = 0) (hν : IsRowSelfDual ψ ν d)
    (dn : Measure N) [dn.IsHaarMeasure] [dn.Regular] [dn.IsMulRightInvariant]
    (dn₀ : Measure N₀) [dn₀.IsHaarMeasure] [dn₀.Regular] [dn₀.IsMulRightInvariant]
    (μ : Measure Q) (μ₀ : Measure Q₀)
    (hμ : IsCompatible N η[n + 1] dn μ) (hμ₀ : IsCompatible N₀ η[n] dn₀ μ₀)
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F ν n μ μ₀ κ) (c : ℝ≥0) (hc₀ : 0 < c)
    (ℓ₁ : glFunctionals ψ r π₁) (ℓ₂ : glFunctionals ψ r π₂)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsAdmissible π₂)
    (hsc : GeneralLinear.IsSupercuspidal π₂) (hirr : π₂.IsIrreducible)
    (hc : ∀ H : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ H)
    (b : InvariantPositiveForm π₂) (hb : IsWhittakerPairingNormalized ψ r π₂ b ℓ₂ dn)
    (hb₀ : IsKirillovPairingNormalized ψ r π₂ ℓ₂ b (c • μ₀))
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)
    (Γ : RatFunc ℂ)
    (hΓ : EqualRankGammaEquation q ψ abv μ ν π₁ (smoothContragredient π₂) ℓ₁
      (hermitianDualWhittakerFunctional F r π₂ ψ ℓ₂ b hπ₂ hc) Γ)
    (v₁ : V₁) (v₂ : V₂) (h₁ : ℓ₁.val v₁ ≠ 0) (h₂ : ℓ₂.val v₂ ≠ 0)
    (hs : ‖((ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹) *
      determinantWeight abv z s‖ < 1)
    (hreg : RationalEvaluation.RegularAt Γ (spectralPoint q s))
    (a : ℂ) (ha : IsLeviLocalCoefficientAt r r ψ ρ
      (pairFunctional ℓ₁.val ℓ₂.val) (pairFunctional ℓ₁.val ℓ₂.val) M M M
      ((T).shahidiSourceFunctions π₁ π₂ s) a) :
    ((κ / (c : ℝ) : ℝ) : ℂ) * a =
      (ω₂ (-1) : ℂ) ^ d * RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) Γ := by
  let φ := equalRankJacquetUnitTest F n M
  obtain ⟨f, hf⟩ := exists_equalRankLowerCellSeed F r π₁ π₂ s v₁ v₂ hπ₁ hπ₂.1 φ
  let f' := R w₀⁻¹ f
  have hmem : E f' ∈ (T).shahidiSourceFunctions π₁ π₂ s := ⟨f', rfl⟩
  obtain ⟨ha₀, A, x, y, hA, hx, hy, hxy⟩ := ha (E f') hmem
  obtain ⟨Γₓ, hΓₓ, Lₓ, hLₓ, hxL⟩ := hx
  obtain ⟨L, hL, hLC, hLΓ⟩ := exists_compactOpen_radical_contains F Γₓ hΓₓ
    ((Lₓ : Set Mat) ∪ (B : Set Mat)) (hLₓ.union (isCompact_unit_lattice F n))
  have hsrc := (hxL L hL (fun _ h => hLC (Or.inl h)) hLΓ).2
  rw [equalRankLowerCell_sourceTruncation F r π₁ π₂ s ℓ₁.val ℓ₂.val v₁ v₂ M _ ψ φ f hf,
    jacquetUnitTest_integral F n M ψ hψ L (fun _ h => hLC (Or.inr h)), mul_one] at hsrc
  obtain ⟨Γᵧ, hΓᵧ, Lᵧ, hLᵧ, hyL⟩ := hy
  obtain ⟨l₁, hl₁, hsource⟩ := exists_equalRankSourceBlockFixed F r π₁ π₂ s hπ₁ v₁ f
  obtain ⟨l₂, _, htrunc⟩ := exists_equalRankJacquetTruncations F r Γᵧ hΓᵧ
  let l := max l₁ l₂
  have hl := hsource l (le_max_left _ _)
  let H := (K₀ l).toSubgroup.map (kirillovInclusion r : G₀ →* G)
  have hHK : ∀ k ∈ H, k ∈ K l := by
    rintro k ⟨u, hu, rfl⟩
    exact kirillovInclusion_mem_principalLevel F n u hu
  have hfix₁ (k : G₀) (hk : k ∈ K₀ l) : π₁ (kirillovInclusion r k) v₁ = v₁ :=
    (hl _ (kirillovInclusion_mem_principalLevel F n k hk)).1
  let νKir := c • μ₀
  let : μ₀.Regular := hμ₀.regular
  let : μ₀.IsOpenPosMeasure := hμ₀.isOpenPosMeasure
  let : IsFiniteMeasureOnCompacts νKir := inferInstanceAs (IsFiniteMeasureOnCompacts (c • μ₀))
  let : νKir.IsOpenPosMeasure := by
    constructor
    intro S hS hS₀
    change (c • μ₀) S ≠ 0
    rw [Measure.coe_nnreal_smul_apply]
    exact mul_ne_zero (by exact_mod_cast hc₀.ne') (hS.measure_pos μ₀ hS₀).ne'
  obtain ⟨w, hw₁, hw₀⟩ := exists_equalRankKirillovVector F n π₂ ψ ℓ₂
    (fun h => h₂ (by rw [h]; rfl)) hsc hirr l (by rw [hψ]; omega)
      (((νKir.real (equalRankKirillovOrbit F n l))⁻¹ : ℝ) : ℂ)
  have hw : HasPrincipalKirillovValues F n l ((νKir.real (equalRankKirillovOrbit F n l))⁻¹ : ℝ)
      (fun g => ℓ₂.val (π₂ (kirillovInclusion r g) w)) := ⟨hw₁, hw₀⟩
  have hℓ (v : V₂) (hv : v ∈ fixedVectors π₂ H) : ℓ₂.val v = b.rightFunctional w v := by
    exact (equalRankKirillovPairing_of_principalValues F n π₂ ψ ℓ₂ νKir b hb₀ l v w
      (fun k hk => hv ⟨kirillovInclusion r k, ⟨k, hk, rfl⟩⟩) hw).symm
  obtain ⟨Jw, hJw⟩ := hπ₂.1 w
  obtain ⟨j₀, hj₀, hj₀J⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier r
    (Jw.isOpen.mem_nhds Jw.one_mem)
  let j := max j₀ l
  have hj : 0 < j := hj₀.trans_le (le_max_left _ _)
  have hjl : l ≤ j := le_max_right _ _
  have hvj (k : G) (hk : k ∈ K j) : π₁ k v₁ = v₁ :=
    (hl k (Conductor.principalLevelSubgroup_antitone F.Carrier r hjl hk)).1
  have hwj (k : G) (hk : k ∈ K j) : π₂ k w = w :=
    hJw ⟨k, hj₀J (Conductor.principalLevelSubgroup_antitone F.Carrier r (le_max_left _ _) hk)⟩
  let ω := (ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹
  let a₀ := equalRankExchangeMellinKernel F r π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂
  let f₀ := equalRankCoefficientProduct F r π₁ π₂ ℓ₁.val (b.rightFunctional w) v₁ v₂
  have hf₀ : HasExchangeMellinCoefficient F r ω f₀ := hasExchangeMellinCoefficient_of_supercuspidal
    F r π₁ π₂ hπ₁ hπ₂.1 hsc hirr ℓ₁.val (b.toSmoothDual hπ₂.1 w) v₁ v₂ hω₁ hω₂
  have he₀ (g : G) : a₀ g = f₀ g * determinantWeight abv g s :=
    equalRankExchangeMellinKernel_eq_product F r π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂ g
  have hI (Φ : SchwartzBruhat Mat) : Integrable (fun g : G => a₀ g * Φ g.val) η[n + 1] := by
    obtain ⟨_, hR⟩ := exists_equalRankMatrixMellinContinuation F r M ω f₀ hf₀ Φ
    have h := (hR s hs).1
    convert h using 1
    funext g
    rw [he₀, GodementJacquet.matrixIntegrand]
    ring
  obtain ⟨C, hC, hCS⟩ := hf₀.2.2
  have hS : Function.support a₀ ⊆ GodementJacquet.scalarSaturation C :=
    fun g hg => hCS (fun h => hg (by rw [he₀, h, zero_mul]))
  obtain ⟨D, hD, hFourier⟩ := equalRankCornerPhase_integral_on_truncation F r ν ψ hj a₀
    (exchangeKernel_fixed F n π₁ π₂ ℓ₁.val b s v₁ v₂ w hvj hwj) C hC hS
  obtain ⟨L, hL, hSₗ, hLΓ, hKL⟩ := htrunc l (le_max_right _ _)
    ((Lᵧ : Set Mat) ∪ (D : Set Mat) ∪ (B : Set Mat))
    ((hLᵧ.union hD).union (isCompact_unit_lattice F n))
  have hBL : (B) ≤ L := fun _ h => hSₗ (Or.inr h)
  have hIₗ : IntegrableOn a₀ (equalRankTruncatedGroup F r L) η[n + 1] := by
    let χ : SchwartzBruhat Mat := Hecke.TestFunction.characteristic ⟨hL.isClosed, L.isOpen⟩ hL
    have hm : MeasurableSet (equalRankTruncatedGroup F r L) :=
      (L.isOpen.preimage Units.continuous_val).measurableSet
    apply (integrable_indicator_iff hm).mp
    convert hI χ using 1
    funext g
    change (equalRankTruncatedGroup F r L).indicator a₀ g =
      a₀ g * (L : Set Mat).indicator (fun _ => (1 : ℂ)) g.val
    by_cases h : g.val ∈ L
    · rw [Set.indicator_of_mem (show g ∈ equalRankTruncatedGroup F r L from h),
        Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem (show g ∉ equalRankTruncatedGroup F r L from h),
        Set.indicator_of_notMem h, mul_zero]
  have he := (hFourier L hL (fun _ h => hSₗ (Or.inl (Or.inr h)))
    (fun k hk => hKL k (Conductor.principalLevelSubgroup_antitone F.Carrier r hjl hk)) hIₗ).2
  have hey := (hyL L hL (fun _ h => hSₗ (Or.inl (Or.inl h))) hLΓ).2
  have hreplace := equalRankSwappedTruncation_replaceFunctional F r π₁ π₂ s M M ψ hπ₁ hπ₂.1 f
    A hA H
    (fun k hk => NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup k
      (equalRankPrincipalLevel_le_integral F r l (hHK k hk)))
    (by rintro _ ⟨k, _, rfl⟩; exact kirillovInclusion_firstColumn F n k)
    (fun k hk => (hl k (hHK k hk)).2) L hL (fun k hk => hKL k (hHK k hk)) ℓ₁.val ℓ₂.val
    (b.rightFunctional w) hℓ
  have ht := equalRankLowerCell_targetTruncation F r π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂
    M ψ hπ₁ hπ₂.1 ω₁ hω₁ φ f hf A hA L hL
    (fun Y hn => jacquetUnitTest_zero F n M (fun h => hn (hBL h))) hI
  rw [jacquetUnitTest_integral F n M ψ hψ L hBL, mul_one] at ht
  have hphase (g : G) : (equalRankCornerCharacter F r ψ).complex g.val =
      equalRankCornerPhase F r ψ g := equalRankCornerCharacter_complex F r ψ g.val
  simp_rw [hphase, mul_comm (equalRankCornerPhase F r ψ _)] at ht
  change _ = (ω₁ (-1) : ℂ) *
    (∫ g in equalRankTruncatedGroup F r L, a₀ g * equalRankCornerPhase F r ψ g ∂η[n + 1]) at ht
  rw [he] at ht
  let I := ∫ g : G, equalRankExchangeRowIntegrand F r π₁ π₂ s ℓ₁.val
    (b.rightFunctional w) v₁ v₂ (equalRankRowPhaseCutoff F r ψ j) g ∂η[n + 1]
  have hyI : y = (ω₁ (-1) : ℂ) * I := hey.symm.trans (hreplace.trans ht)
  have hM := (equalRankExchangeMellin_mul_gamma F n π₁ π₂ ψ ν hψ hν dn dn₀ μ μ₀ hμ hμ₀
    κ hκ c ℓ₁ ℓ₂ hπ₁ hπ₂ hsc hirr hc b hb hω₁ hω₂ Γ hΓ v₁ v₂ w h₂ l hfix₁
    hw hj hvj hwj s hs hreg).2
  change RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) Γ * I = _ at hM
  let ξ := (ω₁ (-1) : ℂ)
  let ε := (ω₂ (-1) : ℂ) ^ d
  let γ := RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) Γ
  let m := ((κ / (c : ℝ) : ℝ) : ℂ)
  let v := ℓ₁.val v₁ * ℓ₂.val v₂
  have hξ : ξ * ξ = 1 := by
    change (ω₁ (-1) : ℂ) * (ω₁ (-1) : ℂ) = _
    rw [← Units.val_mul, ← map_mul, neg_mul_neg, one_mul, map_one, Units.val_one]
  have htest : γ * y = m * ε * v := by
    rw [hyI, mul_left_comm, hM, equalRankExchangeCentralSign]
    change ξ * (m * (ξ * ε) * v) = _
    rw [show ξ * (m * (ξ * ε) * v) = (ξ * ξ) * (m * ε * v) by ring, hξ, one_mul]
  have hε : ε * ε = 1 := by
    dsimp only [ε]
    rw [← mul_pow, ← Units.val_mul, ← map_mul, neg_mul_neg, one_mul, map_one, Units.val_one, one_pow]
  change m * a = ε * γ
  rw [hxy, ← hsrc, ← mul_assoc] at htest
  have h := congrArg (fun t : ℂ => t * a * ε) (mul_right_cancel₀ (mul_ne_zero h₁ h₂) htest)
  calc
    m * a = (m * ε) * a * ε := by
      rw [show (m * ε) * a * ε = (m * a) * (ε * ε) by ring, hε, mul_one]
    _ = (γ * a⁻¹) * a * ε := h.symm
    _ = ε * γ := by rw [mul_assoc γ, inv_mul_cancel₀ ha₀, mul_one, mul_comm]

end Langlands.Shahidi
