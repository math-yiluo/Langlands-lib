import Langlands.BaseChange.SubfieldOrbitalReduction
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.TraceFormula.RigidOrbitalIntegral

/-! # Waldspurger's lemma VI 4 with the normalized parahoric functions

Let `F` be a finite extension of `ℚ_p`, `E/F` a finite extension with ramification index `e` and
residue degree `f` acting `F`-linearly on `F^n` so that `E^×` normalizes the composition chain of
`(f, …, f)`, and `G'` the group of `E`-linear elements of `GL_n(F)`. In the situation of
Waldspurger's lemma VI 3, with `γ = δ γ'` regular semisimple, this module proves Waldspurger's
lemma VI 4 for the functions `f^{ν,e}_α`, the characteristic function of `ζ^{ν s} I_{α^e}` divided
by `mes(I_{α^e})`, and `f^0_{α'}`, the characteristic function of `I_{α'}` in `GL_{n'}(E)` divided
by `mes(I_{α'})`: the weighted orbital integral of `f^{ν,e}_α` at `γ` vanishes unless `f` divides
every block size of `α`, and then equals the weighted orbital integral of `f^0_{α'}` at the
image `γ'_E` of `γ'` in `GL_{n'}(E)`, with `f α' = α`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel IsLocalRing Langlands.BushnellKutzko Langlands.Unramified Langlands.GeneralLinear
open Langlands.BushnellKutzko.SplitTypeJacquet
open MeasureTheory _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula
open SubfieldCommutantGroup SubfieldOrbitalDescent SubfieldOrbitalReduction

universe u v

namespace SubfieldOrbitalLemma

section Generic

variable {G : Type*} [Group G]

/-- The weighted orbit function of a constant multiple of `φ` is that multiple of the weighted
orbit function of `φ`. -/
theorem weightedOrbitFunction_const_mul (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (c : ℂ) (φ : G → ℂ) :
    weightedOrbitFunction ω δ hω (fun x => c * φ x) =
      fun q => c * weightedOrbitFunction ω δ hω φ q := by
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk]
    ring

/-- The weighted orbital integral of a constant multiple of `φ` is that multiple of the weighted
orbital integral of `φ`. -/
theorem weightedOrbitalIntegral_const_mul (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (c : ℂ) (φ : G → ℂ) :
    weightedOrbitalIntegral ω δ hω ν (fun x => c * φ x) =
      c * weightedOrbitalIntegral ω δ hω ν φ := by
  unfold weightedOrbitalIntegral
  rw [weightedOrbitFunction_const_mul, integral_const_mul]

/-- Translating the element by a central `t` and transporting the quotient measure along the
equality of centralizers translates the function by `t`. -/
theorem weightedOrbitalIntegral_central_mul [TopologicalSpace G] [IsTopologicalGroup G]
    (ω : G →* Circle) {t : G}
    (ht : t ∈ Subgroup.center G) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (t * δ), ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (t * δ)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (t * δ)))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (φ : G → ℂ) :
    weightedOrbitalIntegral ω (t * δ) hω'
        (Measure.map (leftQuotientEquivOfEq
          (twistedCentralizer_central_mul (MonoidHom.id G) ht δ).symm) ν) φ =
      weightedOrbitalIntegral ω δ hω ν (fun x => φ (t * x)) := by
  let e := (leftQuotientEquivOfEq
    (twistedCentralizer_central_mul (MonoidHom.id G) ht δ).symm).toMeasurableEquiv
  change (∫ q, weightedOrbitFunction ω (t * δ) hω' φ q ∂Measure.map e ν) = _
  rw [integral_map_equiv e, weightedOrbitalIntegral]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (ω x : ℂ) * φ (x⁻¹ * (t * δ) * x) = (ω x : ℂ) * φ (t * (x⁻¹ * δ * x))
    rw [← mul_assoc x⁻¹ t δ, Subgroup.mem_center_iff.mp ht x⁻¹]
    group

end Generic

section Central

variable {F : Type u} [Field F] [TopologicalSpace F] {E : Type v} [Field E] [Algebra F E] {n : ℕ}
  [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)] {H : Type*} [Group H] [TopologicalSpace H]

/-- The image of `δ ∈ E^×` under an isomorphism `θ` of `subfieldCommutant F E n` with `H` is
central in `H`. -/
theorem map_subfieldScalar_mem_center (θ : subfieldCommutant F E n ≃ₜ* H) (δ : Eˣ) :
    θ (subfieldScalar δ) ∈ Subgroup.center H :=
  Subgroup.mem_center_iff.mpr fun y => (commute_map_subfieldScalar θ.toMulEquiv δ y).eq.symm

/-- `θ⁻¹ (θ(δ) y) = δ θ⁻¹(y)` in `GL_n(F)`. -/
theorem subtype_symm_central_mul (θ : subfieldCommutant F E n ≃ₜ* H) (δ : Eˣ) (y : H) :
    (subfieldCommutant F E n).subtype (θ.symm (θ (subfieldScalar δ) * y)) =
      Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) δ *
        Matrix.GeneralLinearGroup.toLin ((θ.symm y : subfieldCommutant F E n) : GL (Fin n) F)) := by
  rw [map_mul θ.symm, ContinuousMulEquiv.symm_apply_apply, map_mul,
    map_mul Matrix.GeneralLinearGroup.toLin.symm, MulEquiv.symm_apply_apply]
  rfl

/-- If `θ⁻¹ y = γ'` and `γ = δ γ'`, a character of `GL_n(F)` trivial on the centralizer of `γ`,
pulled back along `θ⁻¹`, is trivial on the centralizer of `y` in `H`. -/
theorem comp_symm_eq_one_of_central (θ : subfieldCommutant F E n ≃ₜ* H) (δ : Eˣ) (y : H)
    (ω : GL (Fin n) F →* Circle) (γ' : GL (Fin n) F)
    (hy : ((θ.symm y : subfieldCommutant F E n) : GL (Fin n) F) = γ') (γ : GL (Fin n) F)
    (hγ : γ = Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) δ *
      Matrix.GeneralLinearGroup.toLin γ'))
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ, ω c = 1) :
    ∀ c ∈ twistedCentralizer (MonoidHom.id H) y,
      ((ω.comp (subfieldCommutant F E n).subtype).comp
        (θ.symm : H →* subfieldCommutant F E n)) c = 1 := by
  rw [← hy, ← subtype_symm_central_mul] at hγ
  subst hγ
  intro c hc
  apply comp_symm_eq_one_of_mem_centralizer θ _ ω hω c
  rw [twistedCentralizer_central_mul (MonoidHom.id H) (map_subfieldScalar_mem_center θ δ)]
  exact hc

end Central

section Padic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}
  (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
  [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]

local notation "K" => F.Carrier
local notation "O" => F.canonicalTopologicalData.Integers
local notation "S" => subfieldIntegers F.Carrier E
local notation "V" => (Fin (r + 1) → F.Carrier)
local notation "M" => subfieldUnits K E V
local notation "G'" => subfieldCommutant K E (r + 1)

/-- **Waldspurger VI 4, the vanishing case.** In the situation of Waldspurger VI 3 with `γ'`
`E`-linear, if `f` does not divide every block size of `α`, the weighted orbital integral at
`γ = δ γ'` of any multiple of the characteristic function of `ζ^{ν s} I_{α^e}` vanishes, for
every measure on the quotient by the centralizer. -/
theorem weightedOrbitalIntegral_eq_zero_of_not_dvd
    {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (δ : Eˣ) (ν : ℤ) (b a : Sˣ)
    (hδ : δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (ha : δ ^ (subfieldRamificationIndex K E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
      subfieldIntegerUnits E a)
    (haRes : Algebra.adjoin O {residue S (a : S)} = ⊤)
    (hCop : Int.gcd ν (subfieldRamificationIndex K E : ℤ) = 1)
    (hTame : Nat.Coprime p (subfieldRamificationIndex K E))
    (γ' : GeneralLinear (r + 1) O)
    (hLower : ∀ i j : Fin (r + 1), j < i → γ'.val i j ∈ maximalIdeal O)
    (hDiagonal : ∀ i, γ'.val i i - 1 ∈ maximalIdeal O)
    (hγ'E : Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈ G')
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (hndiv : ¬ ∀ i, subfieldResidueDegree K E ∣ α.size i)
    (γ : GL (Fin (r + 1)) K)
    (hγ : γ = Matrix.GeneralLinearGroup.toLin.symm (M δ * Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')))
    (ω : GL (Fin (r + 1)) K →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ))]
    (νS : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ)))
    (c : ℂ) :
    weightedOrbitalIntegral ω γ hω νS
        (fun x => c * rotationCosetIndicator hπ
          (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN) (ν * s) x) = 0 := by
  subst hγ
  apply weightedOrbitalIntegral_eq_zero_of_forall
  intro x
  by_contra hx
  apply hndiv
  have hx' := right_ne_zero_of_mul hx
  exact (dvd_and_mem_mul_J0_of_rotationCosetIndicator_ne_zero F E hπ hϖ δ ν b a hδ ha haRes
    hCop hTame γ' hLower hDiagonal hγ'E D hD hDE α hN x hx').1

open Classical in
/-- **Waldspurger VI 4, the normalized identity.** In the situation of
`SubfieldOrbitalReduction.weightedOrbitalIntegral_rotationCosetIndicator_eq`, let `γ'_E` be the
image `θ γ'` of `γ'` in `GL_{n'}(E)` and `γ = δ γ'`, with the centralizer measure `μT'` and the
compatible quotient measure `νT'` taken at `γ'_E`, and `μG` positive on open sets. Then the
`ω`-weighted orbital integral at `γ` of `mes(I_{α^e})⁻¹ 1_{ζ^{ν s} I_{α^e}}` equals the
`ω ∘ θ⁻¹`-weighted orbital integral at `γ'_E` of `mes(J0 E (blkOf α'))⁻¹ 1_{J0 E (blkOf α')}`. -/
theorem weightedOrbitalIntegral_normalized_eq
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [MeasurableSpace (GL (Fin (r + 1)) K)] [BorelSpace (GL (Fin (r + 1)) K)]
    {μG : Measure (GL (Fin (r + 1)) K)} [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    [μG.IsOpenPosMeasure]
    {n' : ℕ} [MeasurableSpace (GL (Fin n') E)] [BorelSpace (GL (Fin n') E)]
    {μ' : Measure (GL (Fin n') E)} [μ'.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
    {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (δ : Eˣ) (ν : ℤ) (b a : Sˣ)
    (hδ : δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (ha : δ ^ (subfieldRamificationIndex K E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
      subfieldIntegerUnits E a)
    (haRes : Algebra.adjoin O {residue S (a : S)} = ⊤)
    (hCop : Int.gcd ν (subfieldRamificationIndex K E : ℤ) = 1)
    (hTame : Nat.Coprime p (subfieldRamificationIndex K E))
    (γ' : GeneralLinear (r + 1) O)
    (hLower : ∀ i j : Fin (r + 1), j < i → γ'.val i j ∈ maximalIdeal O)
    (hDiagonal : ∀ i, γ'.val i i - 1 ∈ maximalIdeal O)
    (hγ'E : Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈ G')
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (hdiv : ∀ i, subfieldResidueDegree K E ∣ α.size i)
    (θ : G' ≃ₜ* GL (Fin n') E) (α' : BlockShape n')
    (hθJ : ∀ g : G', (g : GL (Fin (r + 1)) K) ∈
        J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)) ↔
      θ g ∈ J0 E (blkOf α'))
    (γ'E : GL (Fin n') E)
    (hγ'E' : ((θ.symm γ'E : G') : GL (Fin (r + 1)) K) =
      Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')
    (γ : GL (Fin (r + 1)) K)
    (hγ : γ = Matrix.GeneralLinearGroup.toLin.symm (M δ * Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')))
    (hreg : (γ : Matrix (Fin (r + 1)) (Fin (r + 1)) K).charpoly.Separable)
    [MeasurableSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ)]
    [BorelSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ)]
    {μS : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ)}
    [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
    {μT' : Measure (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E)}
    [μT'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT'] [μT'.IsOpenPosMeasure]
    (hmap : μS.map Subtype.val = μT'.map
      fun t : twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E =>
        ((θ.symm t.1 : G') : GL (Fin (r + 1)) K))
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E))]
    {νS : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ))}
    (hνS : IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ) μG μS νS)
    {νT' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E))}
    (hνT' : IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E) μ' μT' νT')
    (ω : GL (Fin (r + 1)) K →* Circle) (hωc : Continuous ω)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) K)) γ, ω c = 1)
    (hωK : ∀ κ ∈ J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)),
      ω κ = 1)
    (hint : Integrable (weightedOrbitFunction ω γ hω (fun x =>
      (((μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)))).toReal⁻¹ :
        ℝ) : ℂ) * rotationCosetIndicator hπ
          (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN) (ν * s) x)) νS) :
    weightedOrbitalIntegral ω γ hω νS (fun x =>
      (((μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)))).toReal⁻¹ :
        ℝ) : ℂ) * rotationCosetIndicator hπ
          (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN) (ν * s) x) =
      weightedOrbitalIntegral ((ω.comp (subfieldCommutant K E (r + 1)).subtype).comp
          (θ.symm : GL (Fin n') E →* G')) γ'E
        (comp_symm_eq_one_of_central θ δ γ'E ω _ hγ'E' γ hγ hω) νT'
        (fun y => (((μ' (J0 E (blkOf α'))).toReal⁻¹ : ℝ) : ℂ) *
          if y ∈ J0 E (blkOf α') then 1 else 0) := by
  have ht := map_subfieldScalar_mem_center θ δ
  have hT := twistedCentralizer_central_mul (MonoidHom.id (GL (Fin n') E)) ht γ'E
  have hγγ : (subfieldCommutant K E (r + 1)).subtype (θ.symm (θ (subfieldScalar δ) * γ'E)) = γ := by
    rw [hγ, subtype_symm_central_mul, hγ'E']
  subst hγγ
  -- the measures at `θ(δ) γ'_E`
  have : (μT'.map (subgroupContinuousMulEquivOfEq hT.symm)).IsMulRightInvariant :=
    isMulRightInvariant_map _ μT'
  have : IsFiniteMeasureOnCompacts (μT'.map (subgroupContinuousMulEquivOfEq hT.symm)) :=
    Measure.IsFiniteMeasureOnCompacts.map μT' (subgroupContinuousMulEquivOfEq hT.symm).toHomeomorph
  have : (μT'.map (subgroupContinuousMulEquivOfEq hT.symm)).IsOpenPosMeasure :=
    (subgroupContinuousMulEquivOfEq hT.symm).continuous.isOpenPosMeasure_map
      (subgroupContinuousMulEquivOfEq hT.symm).surjective
  let _ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E))
    (θ (subfieldScalar δ) * γ'E))) := borel _
  have : BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id (GL (Fin n') E))
    (θ (subfieldScalar δ) * γ'E))) := ⟨rfl⟩
  have hνT : IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin n') E))
      (θ (subfieldScalar δ) * γ'E)) μ' (μT'.map (subgroupContinuousMulEquivOfEq hT.symm))
      (νT'.map (leftQuotientEquivOfEq hT.symm)) := by
    have h := isCompatible_map_equiv (ContinuousMulEquiv.refl (GL (Fin n') E)) _ _
      (subgroupContinuousMulEquivOfEq hT.symm) (fun _ => rfl) (leftQuotientEquivOfEq hT.symm)
      (fun _ => rfl) μ' μT' νT' hνT'
    rwa [show Measure.map (ContinuousMulEquiv.refl (GL (Fin n') E)) μ' = μ' from
      Measure.map_id] at h
  have hmapT : μS.map Subtype.val = (μT'.map (subgroupContinuousMulEquivOfEq hT.symm)).map
      fun t : twistedCentralizer (MonoidHom.id (GL (Fin n') E)) (θ (subfieldScalar δ) * γ'E) =>
        ((θ.symm t.1 : G') : GL (Fin (r + 1)) K) := by
    have hf : Measurable (subgroupContinuousMulEquivOfEq hT.symm :
        twistedCentralizer (MonoidHom.id (GL (Fin n') E)) γ'E →
          twistedCentralizer (MonoidHom.id (GL (Fin n') E)) (θ (subfieldScalar δ) * γ'E)) :=
      (subgroupContinuousMulEquivOfEq hT.symm).continuous.measurable
    have hg : Measurable fun t : twistedCentralizer (MonoidHom.id (GL (Fin n') E))
        (θ (subfieldScalar δ) * γ'E) => ((θ.symm t.1 : G') : GL (Fin (r + 1)) K) :=
      (continuous_subtype_val.comp (θ.symm.continuous.comp continuous_subtype_val)).measurable
    rw [hmap, Measure.map_map hg hf]
    rfl
  -- the normalizing factor is a nonzero real number
  have hJ0 : (μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)))).toReal
      ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(isOpen_J0 hπ _).measure_ne_zero μG ⟨1, Subgroup.one_mem _⟩,
      (isCompact_J0 hπ _).measure_ne_top⟩
  have hc : (((μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1)
      hN)))).toReal⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero hJ0
  rw [weightedOrbitFunction_const_mul] at hint
  have hint' := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hint
  have hSOR := weightedOrbitalIntegral_rotationCosetIndicator_eq F E hπ hϖ δ ν b a hδ ha haRes
    hCop hTame γ' hLower hDiagonal hγ'E D hD hDE α hN hdiv θ α' hθJ (θ (subfieldScalar δ) * γ'E)
    hγ hreg hmapT hνS hνT ω hωc hω hωK hint'
  rw [weightedOrbitalIntegral_const_mul, hSOR, weightedOrbitalIntegral_central_mul _ ht γ'E
    (comp_symm_eq_one_of_central θ δ γ'E ω _ hγ'E' _ hγ hω), weightedOrbitalIntegral_const_mul]
  simp only [inv_mul_cancel_left]
  rw [Complex.real_smul, div_eq_mul_inv]
  push_cast
  have ha' : ((μG (J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1)
      hN)))).toReal : ℂ) ≠ 0 := by
    exact_mod_cast hJ0
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]

end Padic

end SubfieldOrbitalLemma

open SubfieldOrbitalReduction SubfieldOrbitalLemma

section Summary

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

open Classical in
/-- **Waldspurger's lemma VI 4.** Let `F` be a finite extension of `ℚ_p` with uniformizer `π`,
and `E/F` a finite extension with ramification index `e` and residue degree `f`, carrying its
`F`-module topology and a structure of non-archimedean local field whose integer ring is
identified by `φ` with the integral closure of `𝒪_F` in `E`. Let `E` act `F`-linearly on `F^n`
(`n = r + 1`) so that `E^×` normalizes the composition chain of the shape `(f, …, f)`, and let `α`
be a block shape of `s` with `e s = n`. In the situation of Waldspurger VI 3 (`ϖ` a uniformizer
of `E`, `δ = b ϖ^ν` with `b` a unit, `δ^e π^{-ν}` a unit `a` whose residue generates the residue
field of `E` over that of `F`, `gcd(ν, e) = 1`, `p ∤ e`, and `γ'` integral and `E`-linear with
entries below the diagonal in the maximal ideal and diagonal entries `≡ 1`), let `γ = δ γ'` and
`ζ` the Iwahori rotation of `π`. Then:

* if `f` does not divide every block size of `α`, for every character `ω` of `GL_n(F)` trivial on
  the centralizer of `γ`, every measure `νS` on the quotient by that centralizer and every
  constant `c`, the `ω`-weighted orbital integral at `γ` of `c · 1_{ζ^{ν s} I_{α^e}}` is `0`;
* if `f` divides every block size of `α`, there are an isomorphism of topological groups
  `θ : G' → GL_{n'}(E)` (`G'` the `E`-linear elements of `GL_n(F)`, `n' = dim_E F^n`) and a block
  shape `α'` of `n'` with as many blocks as `α` and `f α'_i = α_i`, such that `g ∈ G'` lies in
  `I_{α^e}` exactly when `θ g ∈ J0 E (blkOf α')`, `det_F g = N_{E/F}(det_E (θ g))`, `θ` sends
  `δ ∈ E^×` to the scalar matrix `δ`, and: in the situation above, for `γ'_E = θ γ'`, `γ` of
  separable characteristic polynomial, all left invariant measures `μG` on `GL_n(F)` and `μ'` on
  `GL_{n'}(E)` (finite on compact sets, positive on open sets), right invariant measures `μS` on
  the centralizer of `γ` in `GL_n(F)` and `μT'` on the centralizer of `γ'_E` in `GL_{n'}(E)` that
  correspond under `θ⁻¹`, compatible quotient measures `νS`, `νT'`, and every continuous
  character `ω` of `GL_n(F)` trivial on the centralizer of `γ` and on `I_{α^e}`: if the orbit
  integrand on `GL_n(F)` is integrable, the `ω`-weighted orbital integral at `γ` of
  `f^{ν,e}_α = mes(I_{α^e})⁻¹ 1_{ζ^{ν s} I_{α^e}}` equals the `ω ∘ θ⁻¹`-weighted orbital integral
  at `γ'_E` of `f^0_{α'} = mes(J0 E (blkOf α'))⁻¹ 1_{J0 E (blkOf α')}`. -/
def SubfieldOrbitalLemmaStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F.Carrier E]
    [ValuativeRel E] [IsNonarchimedeanLocalField E]
    (φ : subfieldIntegers F.Carrier E ≃+* 𝒪[E]),
    (∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a) →
    ∀ [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]
      (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
      (D : BlockShape (r + 1)), (∀ j, D.size j = subfieldResidueDegree F.Carrier E) →
      (∀ x : Eˣ, subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) x ∈
        (compositionChain hπ D).stabilizer) →
      ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F.Carrier E * s = r + 1),
      ((¬ ∀ i, subfieldResidueDegree F.Carrier E ∣ α.size i) →
        ∀ (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
          (δ : Eˣ) (ν : ℤ) (b a : (subfieldIntegers F.Carrier E)ˣ),
        δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
        δ ^ (subfieldRamificationIndex F.Carrier E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
          subfieldIntegerUnits E a →
        Algebra.adjoin F.canonicalTopologicalData.Integers
          {residue (subfieldIntegers F.Carrier E) (a : subfieldIntegers F.Carrier E)} = ⊤ →
        Int.gcd ν (subfieldRamificationIndex F.Carrier E : ℤ) = 1 →
        Nat.Coprime p (subfieldRamificationIndex F.Carrier E) →
        ∀ (γ' : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
        (∀ i j : Fin (r + 1), j < i →
          γ'.val i j ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
        (∀ i, γ'.val i i - 1 ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
        Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈
          subfieldCommutant F.Carrier E (r + 1) →
        ∀ γ : GL (Fin (r + 1)) F.Carrier,
        γ = Matrix.GeneralLinearGroup.toLin.symm
          (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ *
            Matrix.GeneralLinearGroup.toLin
              (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) →
        ∀ (ω : GL (Fin (r + 1)) F.Carrier →* Circle)
          (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ, ω c = 1)
          [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ))]
          (νS : Measure (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ))) (c : ℂ),
        weightedOrbitalIntegral ω γ hω νS
          (fun x => c * rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s) x) = 0) ∧
      ((∀ i, subfieldResidueDegree F.Carrier E ∣ α.size i) →
      ∃ (θ : subfieldCommutant F.Carrier E (r + 1) ≃ₜ* GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)
        (α' : BlockShape (Module.finrank E (Fin (r + 1) → F.Carrier))),
        α'.length = α.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j →
          subfieldResidueDegree F.Carrier E * α'.size i = α.size j) ∧
        (∀ g : subfieldCommutant F.Carrier E (r + 1),
          (g : GL (Fin (r + 1)) F.Carrier) ∈ J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)) ↔
            θ g ∈ J0 E (blkOf α')) ∧
        (∀ g : subfieldCommutant F.Carrier E (r + 1),
          Matrix.GeneralLinearGroup.det (g : GL (Fin (r + 1)) F.Carrier) =
            Units.map (Algebra.norm F.Carrier : E →* F.Carrier)
              (Matrix.GeneralLinearGroup.det (θ g))) ∧
        (∀ δ : Eˣ, ((θ (subfieldScalar δ) : GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E) :
            Matrix (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E) = Matrix.scalar (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) (δ : E)) ∧
        ∀ (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
          (δ : Eˣ) (ν : ℤ) (b a : (subfieldIntegers F.Carrier E)ˣ),
        δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
        δ ^ (subfieldRamificationIndex F.Carrier E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
          subfieldIntegerUnits E a →
        Algebra.adjoin F.canonicalTopologicalData.Integers
          {residue (subfieldIntegers F.Carrier E) (a : subfieldIntegers F.Carrier E)} = ⊤ →
        Int.gcd ν (subfieldRamificationIndex F.Carrier E : ℤ) = 1 →
        Nat.Coprime p (subfieldRamificationIndex F.Carrier E) →
        ∀ (γ' : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
        (∀ i j : Fin (r + 1), j < i →
          γ'.val i j ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
        (∀ i, γ'.val i i - 1 ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
        Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ' ∈
          subfieldCommutant F.Carrier E (r + 1) →
        ∀ (γ'E : GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)
          (hγ'E' : ((θ.symm γ'E : subfieldCommutant F.Carrier E (r + 1)) :
            GL (Fin (r + 1)) F.Carrier) =
              Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ'),
        ∀ (γ : GL (Fin (r + 1)) F.Carrier)
          (hγ : γ = Matrix.GeneralLinearGroup.toLin.symm
            (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ *
              Matrix.GeneralLinearGroup.toLin
                (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ'))),
        (γ : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier).charpoly.Separable →
        ∀ [MeasurableSpace (GL (Fin (r + 1)) F.Carrier)] [BorelSpace (GL (Fin (r + 1)) F.Carrier)]
          [MeasurableSpace (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)] [BorelSpace (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)]
          (μG : Measure (GL (Fin (r + 1)) F.Carrier)) [μG.IsMulLeftInvariant]
          [IsFiniteMeasureOnCompacts μG] [μG.IsOpenPosMeasure]
          (μ' : Measure (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E))
          [μ'.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
          [MeasurableSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ)]
          [BorelSpace (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ)]
          (μS : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ))
          [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
          (μT' : Measure (twistedCentralizer (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γ'E))
          [μT'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT'] [μT'.IsOpenPosMeasure],
        μS.map Subtype.val = μT'.map (fun t : twistedCentralizer
            (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γ'E =>
          ((θ.symm t.1 : subfieldCommutant F.Carrier E (r + 1)) : GL (Fin (r + 1)) F.Carrier)) →
        ∀ [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ))]
          [BorelSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ))]
          [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γ'E))]
          [BorelSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γ'E))]
          (νS : Measure (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ)))
          (νT' : Measure (LeftQuotient
            (twistedCentralizer (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γ'E))),
        IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ)
          μG μS νS →
        IsCompatible (twistedCentralizer (MonoidHom.id (GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E)) γ'E) μ' μT' νT' →
        ∀ (ω : GL (Fin (r + 1)) F.Carrier →* Circle), Continuous ω →
        ∀ (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin (r + 1)) F.Carrier)) γ,
          ω c = 1),
        (∀ κ ∈ J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)), ω κ = 1) →
        Integrable (weightedOrbitFunction ω γ hω (fun x =>
          (((μG (J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)))).toReal⁻¹ : ℝ) : ℂ) *
            rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s) x)) νS →
        weightedOrbitalIntegral ω γ hω νS (fun x =>
            (((μG (J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)))).toReal⁻¹ : ℝ) : ℂ) *
              rotationCosetIndicator hπ (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN) (ν * s) x) =
          weightedOrbitalIntegral
            ((ω.comp (subfieldCommutant F.Carrier E (r + 1)).subtype).comp
              (θ.symm : GL (Fin (Module.finrank E (Fin (r + 1) → F.Carrier))) E →* subfieldCommutant F.Carrier E (r + 1)))
            γ'E (comp_symm_eq_one_of_central θ δ γ'E ω _ hγ'E' γ hγ hω) νT'
            (fun y => (((μ' (J0 E (blkOf α'))).toReal⁻¹ : ℝ) : ℂ) *
              if y ∈ J0 E (blkOf α') then 1 else 0))

theorem subfieldOrbitalLemma : SubfieldOrbitalLemmaStatement.{u, v} := by
  intro p _ F r E _ _ _ _ _ _ _ _ φ hφ _ _ π hπ D hD hDE s α hN
  refine ⟨?_, ?_⟩
  · intro hndiv ϖ hϖ δ ν b a hδ ha haRes hCop hTame γ' hLower hDiagonal hγ'E γ hγ ω hω _ νS c
    exact weightedOrbitalIntegral_eq_zero_of_not_dvd F E hπ hϖ δ ν b a hδ ha haRes hCop hTame γ'
      hLower hDiagonal hγ'E D hD hDE α hN hndiv γ hγ ω hω νS c
  · intro hdiv
    obtain ⟨θ, α', hlen, hsize, hJ, hdet, hscalar, -⟩ :=
      subfieldOrbitalReduction p F r E φ hφ π hπ D hD hDE s α hN hdiv
    refine ⟨θ, α', hlen, hsize, hJ, hdet, hscalar, ?_⟩
    intro ϖ hϖ δ ν b a hδ ha haRes hCop hTame γ' hLower hDiagonal hγ'E γ'E hγ'E' γ hγ hreg _ _ _ _
      μG _ _ _ μ' _ _ _ _ _ μS _ _ _ μT' _ _ _ hmap _ _ _ _ νS νT' hνS hνT' ω hωc hω hωK hint
    exact weightedOrbitalIntegral_normalized_eq F E hπ hϖ δ ν b a hδ ha haRes hCop hTame γ'
      hLower hDiagonal hγ'E D hD hDE α hN hdiv θ α' hJ γ'E hγ'E' γ hγ hreg hmap hνS hνT' ω hωc
      hω hωK hint

end Summary

end Langlands.BaseChange
