import Langlands.Covering.KazhdanPatterson.KPWeylCocycleFactors

/-! # Reduction of the Weyl composition law to simple reflections -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions permutationInversionCount)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

section Canonical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)

/-- Every inducing datum and every lift of a permutation matrix have a regularized family for
    the normalized Haar measure. This follows from the Laurent continuation
    `KPIntertwiningRationalityAtCover`. -/
def KPRegularizedFamiliesExist : Prop :=
  ∀ (X : KPPrincipalSeriesCharacter σ D ε) (w : Equiv.Perm (Fin (s + 1))) (g : σ.Extension)
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)),
    IsKPIntertwiningHaarMeasure σ D hn μF w g μ →
      ∃ R : KPUnramifiedIntertwinerFamily hϖ hn X hg,
        IsKPRegularizedIntegralFamily hϖ hn X hg H c hA hσ μ R

/-- The maps on scalar functions of the regularized family of `X` for the lift `g`, chosen through
    `hex` with the normalized Haar measure. -/
def kpCanonicalScalarFamily (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (z : Fin (s + 1) → ℂˣ) :
    (σ.Extension → ℂ) → σ.Extension → ℂ :=
  KPPrincipalSeriesIntertwiner.scalarOp hn
    ((hex X w g hg _ (exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hμF w g).choose_spec).choose z)

variable {hϖ hn H c hA hσ μF hμF}

/-- Every regularized family with the normalized Haar measure has the canonical scalar maps. -/
theorem scalarOp_eq_kpCanonicalScalarFamily (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF w g μ)
    {R : KPUnramifiedIntertwinerFamily hϖ hn X hg}
    (hR : IsKPRegularizedIntegralFamily hϖ hn X hg H c hA hσ μ R) (z : Fin (s + 1) → ℂˣ) :
    KPPrincipalSeriesIntertwiner.scalarOp hn (R z) =
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z := by
  let : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have hn₀ : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  unfold kpCanonicalScalarFamily
  generalize_proofs h₀ h₁
  have hμμ : μ = h₀.choose :=
    (eq_kpInversionMeasure hg μF μ hμ).trans (eq_kpInversionMeasure hg μF _ h₀.choose_spec).symm
  rw [hμμ] at hR
  rw [IsKPRegularizedIntegralFamily.unique hϖ hn X hg H c hA hσ hR h₁.choose_spec
    (isOpen_kpUnramifiedConvergenceChamber hϖ X H c hA hσ w)
    (kpUnramifiedConvergenceChamber_nonempty hϖ X H c hA hσ w hn₀)]

/-- The canonical scalar maps depend only on the inducing datum, the lift and the permutation. -/
theorem kpCanonicalScalarFamily_congr (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    {X X' : KPPrincipalSeriesCharacter σ D ε} {w w' : Equiv.Perm (Fin (s + 1))}
    {g g' : σ.Extension} (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    (hg' : projection σ g' = GeneralLinear.permutation (s + 1) F w')
    (eX : X = X') (eg : g = g') (ew : w = w') (z : Fin (s + 1) → ℂˣ) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z =
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X' hg' z := by
  subst eX eg ew
  rfl

/-- The canonical scalar map on the scalar function of a vector is the scalar function of the
    image of the vector under any regularized family with the normalized measure. -/
theorem kpCanonicalScalarFamily_scalarValue (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF w g μ)
    {R : KPUnramifiedIntertwinerFamily hϖ hn X hg}
    (hR : IsKPRegularizedIntegralFamily hϖ hn X hg H c hA hσ μ R) (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).weylTwist hg).scalarValue
        hn (R z u) := by
  rw [← scalarOp_eq_kpCanonicalScalarFamily hex X hg hμ hR z,
    KPPrincipalSeriesIntertwiner.scalarOp_scalarValue]

variable (hμF) in
include hμF in
/-- Existence of a regularized family for the normalized measure, with the measure. -/
theorem KPRegularizedFamiliesExist.exists (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) :
    ∃ (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g))
      (R : KPUnramifiedIntertwinerFamily hϖ hn X hg),
      IsKPIntertwiningHaarMeasure σ D hn μF w g μ ∧
        IsKPRegularizedIntegralFamily hϖ hn X hg H c hA hσ μ R := by
  obtain ⟨μ, hμ⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hμF w g
  obtain ⟨R, hR⟩ := hex X w g hg μ hμ
  exact ⟨μ, R, hμ, hR⟩

/-- The canonical scalar map sends scalar functions of the twist `X_z` to scalar functions of the
    twist `(X^g)_{z ∘ w⁻¹}`. -/
theorem kpCanonicalScalarFamily_mem_range (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    ∃ u' : (letI := D.topology; ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ
        (X.weylTwist hg) (fun i => z (w.symm i))).principalSeries hn).obj),
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ (X.weylTwist hg)
          (fun i => z (w.symm i))).scalarValue hn u' =
        kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
          ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) := by
  obtain ⟨μ, R, hμ, hR⟩ := hex.exists hμF X hg
  refine ⟨KPPrincipalSeriesIntertwiner.castTarget hn (X.unramifiedTwist_weylTwist hϖ z hg) (R z) u, ?_⟩
  funext x
  rw [KPPrincipalSeriesIntertwiner.scalarValue_castTarget_apply,
    kpCanonicalScalarFamily_scalarValue hex X hg hμ hR z u]

/-- The canonical scalar maps are homogeneous on scalar functions of vectors. -/
theorem kpCanonicalScalarFamily_smul (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (z : Fin (s + 1) → ℂˣ) (a : ℂ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
        (a • (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
      a • kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) := by
  obtain ⟨μ, R, hμ, hR⟩ := hex.exists hμF X hg
  have hsmul : a • (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue
      hn u = (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
        (a • u) := rfl
  rw [hsmul, kpCanonicalScalarFamily_scalarValue hex X hg hμ hR z,
    kpCanonicalScalarFamily_scalarValue hex X hg hμ hR z, map_smul]
  rfl

/-- Kazhdan–Patterson, Proposition I.2.3(a), for the canonical scalar maps: when the lengths add,
    the map of the product lift is the composite of the maps of the factors, the left one for the
    Weyl pullback at the transported parameters. -/
theorem kpCanonicalScalarFamily_comp_of_length_add
    (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF) (X : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂))
    (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
      permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)
    (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₁₂ z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z (w₂.symm i))
        (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
          ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u)) := by
  obtain ⟨μ₂, R₂, hμ₂, hR₂⟩ := hex.exists hμF X h₂
  obtain ⟨μ₁, R₁, hμ₁, hR₁⟩ := hex.exists hμF (X.weylTwist h₂) h₁
  obtain ⟨μ₁₂, R₁₂, hμ₁₂, hR₁₂⟩ := hex.exists hμF X h₁₂
  have hcomp := IsKPRegularizedIntegralFamily.comp_of_length_add hϖ hn X H c hA hσ h₁ h₂ h₁₂ hlen
    μF hμF hμ₁ hμ₂ hμ₁₂ hR₁ hR₂ hR₁₂
  rw [← scalarOp_eq_kpCanonicalScalarFamily hex X h₁₂ hμ₁₂ hR₁₂ z,
    ← scalarOp_eq_kpCanonicalScalarFamily hex X h₂ hμ₂ hR₂ z,
    ← scalarOp_eq_kpCanonicalScalarFamily hex (X.weylTwist h₂) h₁ hμ₁ hR₁, hcomp]
  unfold kpUnramifiedIntertwinerFamilyComp
  rw [KPPrincipalSeriesIntertwiner.scalarOp_castTarget, KPPrincipalSeriesIntertwiner.scalarOp_comp,
    KPPrincipalSeriesIntertwiner.scalarOp_castTarget]

/-- For a lift `g` of the identity permutation the canonical scalar map is multiplication by
    `ε(g)⁻¹`. -/
theorem kpCanonicalScalarFamily_one (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F 1) (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
      (ε.val g.left : ℂ)⁻¹ •
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u := by
  obtain ⟨μ, R, hμ, hR⟩ := hex.exists hμF X hg
  rw [kpCanonicalScalarFamily_scalarValue hex X hg hμ hR z]
  funext x
  exact IsKPRegularizedIntegralFamily.scalarValue_one hϖ hn X H c hA hσ μF hμF hμ hR z u x

/-- Multiplying the lift by a coefficient `a` multiplies the canonical scalar map by `ε(a)⁻¹`. -/
theorem kpCanonicalScalarFamily_mul_inl (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (a : rootsOfUnity n F)
    (hg' : projection σ (g * inl σ a) = GeneralLinear.permutation (s + 1) F w)
    (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg' z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
      (ε.val a : ℂ)⁻¹ • kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) := by
  obtain ⟨μ, R, hμ, hR⟩ := hex.exists hμF X hg
  obtain ⟨μ', R', hμ', hR'⟩ := hex.exists hμF X hg'
  rw [kpCanonicalScalarFamily_scalarValue hex X hg hμ hR z,
    kpCanonicalScalarFamily_scalarValue hex X hg' hμ' hR' z]
  funext x
  exact IsKPRegularizedIntegralFamily.scalarValue_mul_inl hϖ hn X H c hA hσ a μF hμF hμ hμ' hR hR'
    z u x

/-- The canonical scalar maps are homogeneous on all functions. -/
theorem kpCanonicalScalarFamily_smul_apply (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (z : Fin (s + 1) → ℂˣ) (a : ℂ)
    (φ : σ.Extension → ℂ) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z (a • φ) =
      a • kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z φ :=
  KPPrincipalSeriesIntertwiner.scalarOp_smul_apply hn _ a φ

end Canonical

/-! ### The cocycle relation for the canonical scalar maps -/

section Cocycle

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @Measure F (borel F)} (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF) (m : ℝ)

/-- The Weyl composition law for the canonical scalar maps at all unramified parameters, with
    all normalizing denominators and scales cleared: for lifts `g₁, g₂` of `w₁, w₂` and the
    Weyl pullback `Q = X^{g₂}`,
    `d_{w₁}(Q_{z∘w₂⁻¹}) d_{w₂}(X_z) a_{w₁w₂}(X) J_{g₁g₂} = d_{w₁w₂}(X_z) a_{w₁}(Q) a_{w₂}(X)
    J_{g₁} J_{g₂}` on scalar functions. -/
def KPCanonicalCocycleAt (X : KPPrincipalSeriesCharacter σ D ε) {w₁ w₂ : Equiv.Perm (Fin (s + 1))}
    {g₁ g₂ : σ.Extension} (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂)) : Prop :=
  ∀ (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj),
    (kpIntertwiningNormalizingDenominator ϖ w₁
        (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ (fun i => z (w₂.symm i))) *
      kpIntertwiningNormalizingDenominator ϖ w₂ (kpUnramifiedRootCharacters hϖ X H c hA hσ z) *
      kpIntertwiningNormalizationScale hn X H c hA hσ m (w₁ * w₂)) •
        kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₁₂ z
          ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
    (kpIntertwiningNormalizingDenominator ϖ (w₁ * w₂) (kpUnramifiedRootCharacters hϖ X H c hA hσ z) *
      kpIntertwiningNormalizationScale hn (X.weylTwist h₂) H c hA hσ m w₁ *
      kpIntertwiningNormalizationScale hn X H c hA hσ m w₂) •
        kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z (w₂.symm i))
          (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
            ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u))

/-- The cocycle relation depends only on the permutations and the values of the lifts. -/
theorem KPCanonicalCocycleAt.congr {X : KPPrincipalSeriesCharacter σ D ε}
    {w₁ w₂ w₁' w₂' : Equiv.Perm (Fin (s + 1))} {g₁ g₂ g₁' g₂' : σ.Extension}
    {h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁}
    {h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂}
    {h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂)}
    (h₁' : projection σ g₁' = GeneralLinear.permutation (s + 1) F w₁')
    (h₂' : projection σ g₂' = GeneralLinear.permutation (s + 1) F w₂')
    (h₁₂' : projection σ (g₁' * g₂') = GeneralLinear.permutation (s + 1) F (w₁' * w₂'))
    (ew₁ : w₁ = w₁') (ew₂ : w₂ = w₂') (eg₁ : g₁ = g₁') (eg₂ : g₂ = g₂')
    (h : KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂) : KPCanonicalCocycleAt hμF hex m X h₁' h₂' h₁₂' := by
  subst ew₁ ew₂ eg₁ eg₂
  exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A permutation without inversions is the identity. -/
theorem eq_one_of_permutationInversionCount_eq_zero {w : Equiv.Perm (Fin (s + 1))}
    (hw : permutationInversionCount (s + 1) w = 0) : w = 1 := by
  by_contra hne
  obtain ⟨k, k', hk, hd⟩ := GeneralLinear.PositiveSpherical.exists_descent hne
  have h := GeneralLinear.permutationInversionCount_mul_simpleReflection hk hd
  omega

/-- The base case: a lift of the identity permutation on the left. -/
theorem kpCanonicalCocycleAt_one (X : KPPrincipalSeriesCharacter σ D ε)
    {w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F 1)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (1 * w₂)) :
    KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂ := by
  intro z u
  have hg₁ : g₁ * g₂ = g₂ * inl σ g₁.left := by
    conv_lhs => rw [eq_inl_of_projection_eq_one h₁]
    exact inl_mul_comm _ _
  have h' : projection σ (g₂ * inl σ g₁.left) = GeneralLinear.permutation (s + 1) F w₂ := by
    rw [← hg₁, h₁₂, one_mul]
  rw [kpCanonicalScalarFamily_congr (hμF := hμF) hex h₁₂ h' rfl hg₁ (one_mul w₂) z,
    kpCanonicalScalarFamily_mul_inl (hμF := hμF) hex X h₂ g₁.left h' z u, one_mul]
  obtain ⟨u', hu'⟩ := kpCanonicalScalarFamily_mem_range (hμF := hμF) hex X h₂ z u
  rw [← hu', kpCanonicalScalarFamily_one (hμF := hμF) hex (X.weylTwist h₂) h₁ _ u', hu',
    kpIntertwiningNormalizingDenominator_one, kpIntertwiningNormalizationScale_one, smul_smul,
    smul_smul]
  congr 1
  ring

/-- The inductive step when the simple reflection `s₀` and `w₂` have additive lengths. -/
theorem kpCanonicalCocycleAt_step_add (X : KPPrincipalSeriesCharacter σ D ε)
    {w₁' s₀ w₂ : Equiv.Perm (Fin (s + 1))} {g₁' gs g₂ : σ.Extension}
    (h₁' : projection σ g₁' = GeneralLinear.permutation (s + 1) F w₁')
    (hs : projection σ gs = GeneralLinear.permutation (s + 1) F s₀)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁ : projection σ (g₁' * gs) = GeneralLinear.permutation (s + 1) F (w₁' * s₀))
    (hs2 : projection σ (gs * g₂) = GeneralLinear.permutation (s + 1) F (s₀ * w₂))
    (h₁₂' : projection σ (g₁' * (gs * g₂)) = GeneralLinear.permutation (s + 1) F (w₁' * (s₀ * w₂)))
    (h₁₂ : projection σ (g₁' * gs * g₂) = GeneralLinear.permutation (s + 1) F (w₁' * s₀ * w₂))
    (hlen₁ : permutationInversionCount (s + 1) (w₁' * s₀) =
      permutationInversionCount (s + 1) w₁' + permutationInversionCount (s + 1) s₀)
    (hlen₂ : permutationInversionCount (s + 1) (s₀ * w₂) =
      permutationInversionCount (s + 1) s₀ + permutationInversionCount (s + 1) w₂)
    (IH : KPCanonicalCocycleAt hμF hex m X h₁' hs2 h₁₂') :
    KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂ := by
  intro z u
  have hIH := IH z u
  obtain ⟨u₂, hu₂⟩ := kpCanonicalScalarFamily_mem_range (hμF := hμF) hex X h₂ z u
  have ha := kpCanonicalScalarFamily_comp_of_length_add (hμF := hμF) hex (X.weylTwist h₂) h₁' hs h₁ hlen₁
    (fun i => z (w₂.symm i)) u₂
  have hb := kpCanonicalScalarFamily_comp_of_length_add (hμF := hμF) hex X hs h₂ hs2 hlen₂ z u
  rw [kpCanonicalScalarFamily_congr (hμF := hμF) hex h₁₂' h₁₂ rfl (mul_assoc _ _ _).symm
    (mul_assoc _ _ _).symm z, ← X.weylTwist_mul hs h₂ hs2, ← mul_assoc w₁' s₀ w₂] at hIH
  have ep : (fun i => z ((s₀ * w₂).symm i)) = (fun i => z (w₂.symm (s₀.symm i))) := rfl
  rw [ep] at hIH
  rw [← hu₂, ha, hu₂, ← hb,
    kpIntertwiningNormalizingDenominator_mul_of_length_add hϖ H c hA hσ (X.weylTwist h₂) hlen₁ hs,
    kpIntertwiningNormalizationScale_mul_of_length_add hn H c hA hσ (X.weylTwist h₂) m hlen₁ hs]
  rw [kpIntertwiningNormalizingDenominator_mul_of_length_add hϖ H c hA hσ X hlen₂ h₂ z,
    kpIntertwiningNormalizationScale_mul_of_length_add hn H c hA hσ X m hlen₂ h₂] at hIH
  funext x
  have hx := congrFun hIH x
  simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
  linear_combination hx

/-- The inductive step when the simple reflection `s₀` shortens `w₂ = s₀ w₂''`. It uses the
    rank-one relation for `s₀` at the Weyl pullback along a lift of `w₂''`. -/
theorem kpCanonicalCocycleAt_step_descent (X : KPPrincipalSeriesCharacter σ D ε)
    {w₁' s₀ w₂'' : Equiv.Perm (Fin (s + 1))} {g₁' gs g₂'' : σ.Extension}
    (h₁' : projection σ g₁' = GeneralLinear.permutation (s + 1) F w₁')
    (hs : projection σ gs = GeneralLinear.permutation (s + 1) F s₀)
    (h₂'' : projection σ g₂'' = GeneralLinear.permutation (s + 1) F w₂'')
    (h₂ : projection σ (gs * g₂'') = GeneralLinear.permutation (s + 1) F (s₀ * w₂''))
    (h₁ : projection σ (g₁' * gs) = GeneralLinear.permutation (s + 1) F (w₁' * s₀))
    (hss : projection σ (gs * gs) = GeneralLinear.permutation (s + 1) F (s₀ * s₀))
    (hss1 : s₀ * s₀ = 1)
    (hs2 : projection σ (gs * (gs * g₂'')) =
      GeneralLinear.permutation (s + 1) F (s₀ * (s₀ * w₂'')))
    (h₁₂' : projection σ (g₁' * (gs * (gs * g₂''))) =
      GeneralLinear.permutation (s + 1) F (w₁' * (s₀ * (s₀ * w₂''))))
    (h₁₂ : projection σ (g₁' * gs * (gs * g₂'')) =
      GeneralLinear.permutation (s + 1) F (w₁' * s₀ * (s₀ * w₂'')))
    (hlen₁ : permutationInversionCount (s + 1) (w₁' * s₀) =
      permutationInversionCount (s + 1) w₁' + permutationInversionCount (s + 1) s₀)
    (hlen₂ : permutationInversionCount (s + 1) (s₀ * w₂'') =
      permutationInversionCount (s + 1) s₀ + permutationInversionCount (s + 1) w₂'')
    (hrank : KPCanonicalCocycleAt hμF hex m (X.weylTwist h₂'') hs hs hss)
    (IH : KPCanonicalCocycleAt hμF hex m X h₁' hs2 h₁₂') :
    KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂ := by
  intro z u
  have hss1' : projection σ (gs * gs) = GeneralLinear.permutation (s + 1) F 1 := by
    rw [hss, hss1]
  have hgss : gs * (gs * g₂'') = g₂'' * inl σ (gs * gs).left := by
    rw [← mul_assoc]
    conv_lhs => rw [eq_inl_of_projection_eq_one hss1']
    exact inl_mul_comm _ _
  have hZ' : projection σ (g₂'' * inl σ (gs * gs).left) =
      GeneralLinear.permutation (s + 1) F w₂'' := by
    rw [← hgss, hs2, ← mul_assoc, hss1, one_mul]
  -- the map of the lift `gs (gs g₂'')` of `w₂''`
  have hZ := kpCanonicalScalarFamily_mul_inl (hμF := hμF) hex X h₂'' (gs * gs).left hZ' z u
  rw [← kpCanonicalScalarFamily_congr (hμF := hμF) hex hs2 hZ' rfl hgss
    (by rw [← mul_assoc, hss1, one_mul]) z] at hZ
  -- the induction hypothesis in the forms of the goal
  have hIH := IH z u
  rw [hZ, kpCanonicalScalarFamily_smul_apply,
    kpCanonicalScalarFamily_congr (hμF := hμF) hex h₁₂' h₁₂ rfl (mul_assoc _ _ _).symm
      (mul_assoc _ _ _).symm z, ← X.weylTwist_mul hs h₂ hs2, ← mul_assoc w₁' s₀ (s₀ * w₂'')] at hIH
  have ep : (fun i => z ((s₀ * (s₀ * w₂'')).symm i)) =
      (fun i => z ((s₀ * w₂'').symm (s₀.symm i))) := rfl
  rw [ep, show s₀ * (s₀ * w₂'') = w₂'' by rw [← mul_assoc, hss1, one_mul]] at hIH
  -- the rank-one relation at the pullback along `g₂''`
  obtain ⟨u'', hu''⟩ := kpCanonicalScalarFamily_mem_range (hμF := hμF) hex X h₂'' z u
  have hR := hrank (fun i => z (w₂''.symm i)) u''
  rw [kpCanonicalScalarFamily_congr (hμF := hμF) hex hss hss1' rfl rfl hss1,
    kpCanonicalScalarFamily_one (hμF := hμF) hex (X.weylTwist h₂'') hss1', hss1,
    kpIntertwiningNormalizingDenominator_one, kpIntertwiningNormalizationScale_one,
    X.weylTwist_mul hs h₂'' h₂, hu''] at hR
  have ep2 : (fun i => z (w₂''.symm (s₀.symm i))) = (fun i => z ((s₀ * w₂'').symm i)) := rfl
  rw [ep2] at hR
  -- the two compositions of length-additive products
  obtain ⟨u₂, hu₂⟩ := kpCanonicalScalarFamily_mem_range (hμF := hμF) hex X h₂ z u
  have ha := kpCanonicalScalarFamily_comp_of_length_add (hμF := hμF) hex (X.weylTwist h₂) h₁' hs h₁ hlen₁
    (fun i => z ((s₀ * w₂'').symm i)) u₂
  have hb := kpCanonicalScalarFamily_comp_of_length_add (hμF := hμF) hex X hs h₂'' h₂ hlen₂ z u
  rw [← hu₂, ha, hu₂, hb, ← hu'',
    kpIntertwiningNormalizingDenominator_mul_of_length_add hϖ H c hA hσ (X.weylTwist h₂) hlen₁ hs,
    kpIntertwiningNormalizationScale_mul_of_length_add hn H c hA hσ (X.weylTwist h₂) m hlen₁ hs,
    kpIntertwiningNormalizingDenominator_mul_of_length_add hϖ H c hA hσ X hlen₂ h₂'' z,
    kpIntertwiningNormalizationScale_mul_of_length_add hn H c hA hσ X m hlen₂ h₂'']
  rw [← hu''] at hIH
  have hRκ := congrArg (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex
    ((X.weylTwist h₂).weylTwist hs) h₁' (fun i => z ((s₀ * w₂'').symm (s₀.symm i)))) hR
  simp only [kpCanonicalScalarFamily_smul_apply] at hRκ
  rw [← hu''] at hRκ
  funext x
  have hx := congrFun hIH x
  have hy := congrFun hRκ x
  simp only [Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  linear_combination
    (kpIntertwiningNormalizingDenominator ϖ s₀
        (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ (fun i => z ((s₀ * w₂'').symm i))) *
      kpIntertwiningNormalizingDenominator ϖ s₀
        (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂'') H c hA hσ (fun i => z (w₂''.symm i)))) * hx +
    (kpIntertwiningNormalizingDenominator ϖ (w₁' * s₀ * (s₀ * w₂''))
        (kpUnramifiedRootCharacters hϖ X H c hA hσ z) *
      kpIntertwiningNormalizationScale hn ((X.weylTwist h₂).weylTwist hs) H c hA hσ m w₁' *
      kpIntertwiningNormalizationScale hn X H c hA hσ m w₂'') * hy

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem simpleReflection_inv_eq (k k' : Fin (s + 1)) :
    (GeneralLinear.simpleReflection k k')⁻¹ = GeneralLinear.simpleReflection k k' := by
  unfold GeneralLinear.simpleReflection
  exact Equiv.swap_inv k k'

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Left multiplication by a simple reflection lengthens `w` when `w⁻¹ k < w⁻¹ k'`. -/
theorem permutationInversionCount_simpleReflection_mul_of_lt {k k' : Fin (s + 1)}
    (hk : k.val + 1 = k'.val) {w : Equiv.Perm (Fin (s + 1))} (h : w⁻¹ k < w⁻¹ k') :
    permutationInversionCount (s + 1) (GeneralLinear.simpleReflection k k' * w) =
      permutationInversionCount (s + 1) w + 1 := by
  rw [← GeneralLinear.permutationInversionCount_inv (GeneralLinear.simpleReflection k k' * w),
    mul_inv_rev, simpleReflection_inv_eq, ← GeneralLinear.permutationInversionCount_inv w]
  have hd : (w⁻¹ * GeneralLinear.simpleReflection k k') k' <
      (w⁻¹ * GeneralLinear.simpleReflection k k') k := by
    simp only [Equiv.Perm.mul_apply, GeneralLinear.simpleReflection, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact h
  have h' := GeneralLinear.permutationInversionCount_mul_simpleReflection hk hd
  rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one] at h'
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Left multiplication by a simple reflection shortens `w` when `w⁻¹ k' < w⁻¹ k`. -/
theorem permutationInversionCount_simpleReflection_mul_of_gt {k k' : Fin (s + 1)}
    (hk : k.val + 1 = k'.val) {w : Equiv.Perm (Fin (s + 1))} (h : w⁻¹ k' < w⁻¹ k) :
    permutationInversionCount (s + 1) (GeneralLinear.simpleReflection k k' * w) + 1 =
      permutationInversionCount (s + 1) w := by
  rw [← GeneralLinear.permutationInversionCount_inv (GeneralLinear.simpleReflection k k' * w),
    mul_inv_rev, simpleReflection_inv_eq, ← GeneralLinear.permutationInversionCount_inv w]
  exact GeneralLinear.permutationInversionCount_mul_simpleReflection hk h

/-- Kazhdan–Patterson, the reduction in the proof of Theorem I.2.6 on printed pp. 67–68: the
    relation for pairs of equal simple reflections implies the Weyl composition law for all
    pairs of permutations. The proof is by induction on the length of `w₁`. -/
theorem kpCanonicalCocycleAt_of_rankOne
    (hrank : ∀ (X : KPPrincipalSeriesCharacter σ D ε) (k k' : Fin (s + 1)), k.val + 1 = k'.val →
      ∀ (g₁ g₂ : σ.Extension)
        (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F (GeneralLinear.simpleReflection k k'))
        (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F (GeneralLinear.simpleReflection k k'))
        (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F
          (GeneralLinear.simpleReflection k k' * GeneralLinear.simpleReflection k k')),
        KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂)
    (X : KPPrincipalSeriesCharacter σ D ε) {w₁ w₂ : Equiv.Perm (Fin (s + 1))}
    {g₁ g₂ : σ.Extension} (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂)) :
    KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂ := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, permutationInversionCount (s + 1) w₁ = ℓ := ⟨_, rfl⟩
  induction ℓ using Nat.strong_induction_on generalizing X w₁ w₂ g₁ g₂ with
  | _ ℓ ih =>
  by_cases hw : w₁ = 1
  · subst hw
    exact kpCanonicalCocycleAt_one hμF hex m X h₁ h₂ h₁₂
  obtain ⟨k, k', hk, hd⟩ := GeneralLinear.PositiveSpherical.exists_descent hw
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, GeneralLinear.simpleReflection k k' = s₀ := ⟨_, rfl⟩
  obtain ⟨gs, hs⟩ : ∃ gs : σ.Extension, projection σ gs = GeneralLinear.permutation (s + 1) F s₀ :=
    ⟨_, by rw [← hs₀]; exact NormalizedTwoCocycle.Extension.projection_sectionMap _ _⟩
  have hrank₀ : ∀ (Y : KPPrincipalSeriesCharacter σ D ε) (g g' : σ.Extension)
      (hg : projection σ g = GeneralLinear.permutation (s + 1) F s₀)
      (hg' : projection σ g' = GeneralLinear.permutation (s + 1) F s₀)
      (hgg : projection σ (g * g') = GeneralLinear.permutation (s + 1) F (s₀ * s₀)),
      KPCanonicalCocycleAt hμF hex m Y hg hg' hgg := by
    intro Y g g' hg hg' hgg
    subst hs₀
    exact hrank Y k k' hk g g' hg hg' hgg
  have hss1 : s₀ * s₀ = 1 := by
    rw [← hs₀]
    exact GeneralLinear.PositiveSpherical.simpleReflection_mul_self k k'
  have hsinv : s₀⁻¹ = s₀ := by rw [← hs₀]; exact simpleReflection_inv_eq k k'
  have hℓs : permutationInversionCount (s + 1) s₀ = 1 := by
    rw [← hs₀]; exact GeneralLinear.permutationInversionCount_simpleReflection hk
  have hlen1' : permutationInversionCount (s + 1) (w₁ * s₀) + 1 =
      permutationInversionCount (s + 1) w₁ := by
    rw [← hs₀]; exact GeneralLinear.permutationInversionCount_mul_simpleReflection hk hd
  have h₁' : projection σ (g₁ * gs⁻¹) = GeneralLinear.permutation (s + 1) F (w₁ * s₀) := by
    rw [map_mul, map_inv, h₁, hs, ← map_inv, ← map_mul, hsinv]
  have hw₁ : w₁ * s₀ * s₀ = w₁ := by rw [mul_assoc, hss1, mul_one]
  have hg₁ : g₁ * gs⁻¹ * gs = g₁ := by group
  have h₁'' : projection σ (g₁ * gs⁻¹ * gs) = GeneralLinear.permutation (s + 1) F (w₁ * s₀ * s₀) := by
    rw [hg₁, hw₁, h₁]
  have hlen₁ : permutationInversionCount (s + 1) (w₁ * s₀ * s₀) =
      permutationInversionCount (s + 1) (w₁ * s₀) + permutationInversionCount (s + 1) s₀ := by
    rw [hw₁, hℓs]; omega
  have hIHlen : permutationInversionCount (s + 1) (w₁ * s₀) < ℓ := by omega
  have hne : w₂⁻¹ k ≠ w₂⁻¹ k' := fun h => by
    have := w₂⁻¹.injective h
    rw [Fin.ext_iff] at this
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `s₀ w₂` is length additive
    have hlen₂ : permutationInversionCount (s + 1) (s₀ * w₂) =
        permutationInversionCount (s + 1) s₀ + permutationInversionCount (s + 1) w₂ := by
      have h := permutationInversionCount_simpleReflection_mul_of_lt hk hlt
      rw [hs₀] at h
      rw [h, hℓs]; omega
    have hs2 : projection σ (gs * g₂) = GeneralLinear.permutation (s + 1) F (s₀ * w₂) := by
      rw [map_mul, hs, h₂, ← map_mul]
    have h₁₂' : projection σ (g₁ * gs⁻¹ * (gs * g₂)) =
        GeneralLinear.permutation (s + 1) F (w₁ * s₀ * (s₀ * w₂)) := by
      rw [map_mul, h₁', hs2, ← map_mul]
    have h₁₂'' : projection σ (g₁ * gs⁻¹ * gs * g₂) =
        GeneralLinear.permutation (s + 1) F (w₁ * s₀ * s₀ * w₂) := by
      rw [map_mul, h₁'', h₂, ← map_mul]
    have IH := ih _ hIHlen X h₁' hs2 h₁₂' rfl
    exact (kpCanonicalCocycleAt_step_add hμF hex m X h₁' hs h₂ h₁'' hs2 h₁₂' h₁₂'' hlen₁ hlen₂
      IH).congr hμF hex m h₁ h₂ h₁₂ hw₁ rfl hg₁ rfl
  · -- `s₀` shortens `w₂`
    have hw₂ : s₀ * (s₀ * w₂) = w₂ := by rw [← mul_assoc, hss1, one_mul]
    have hg₂ : gs * (gs⁻¹ * g₂) = g₂ := by group
    have h₂'' : projection σ (gs⁻¹ * g₂) = GeneralLinear.permutation (s + 1) F (s₀ * w₂) := by
      rw [map_mul, map_inv, hs, h₂, ← map_inv, ← map_mul, hsinv]
    have h₂' : projection σ (gs * (gs⁻¹ * g₂)) =
        GeneralLinear.permutation (s + 1) F (s₀ * (s₀ * w₂)) := by
      rw [hg₂, hw₂, h₂]
    have hlen₂ : permutationInversionCount (s + 1) (s₀ * (s₀ * w₂)) =
        permutationInversionCount (s + 1) s₀ + permutationInversionCount (s + 1) (s₀ * w₂) := by
      have h := permutationInversionCount_simpleReflection_mul_of_gt hk hgt
      rw [hs₀] at h
      rw [hw₂, hℓs]; omega
    have hss : projection σ (gs * gs) = GeneralLinear.permutation (s + 1) F (s₀ * s₀) := by
      rw [map_mul, hs, ← map_mul]
    have hs2 : projection σ (gs * (gs * (gs⁻¹ * g₂))) =
        GeneralLinear.permutation (s + 1) F (s₀ * (s₀ * (s₀ * w₂))) := by
      rw [map_mul, hs, h₂', ← map_mul]
    have h₁₂' : projection σ (g₁ * gs⁻¹ * (gs * (gs * (gs⁻¹ * g₂)))) =
        GeneralLinear.permutation (s + 1) F (w₁ * s₀ * (s₀ * (s₀ * (s₀ * w₂)))) := by
      rw [map_mul, h₁', hs2, ← map_mul]
    have h₁₂'' : projection σ (g₁ * gs⁻¹ * gs * (gs * (gs⁻¹ * g₂))) =
        GeneralLinear.permutation (s + 1) F (w₁ * s₀ * s₀ * (s₀ * (s₀ * w₂))) := by
      rw [map_mul, h₁'', h₂', ← map_mul]
    have IH := ih _ hIHlen X h₁' hs2 h₁₂' rfl
    exact (kpCanonicalCocycleAt_step_descent hμF hex m X h₁' hs h₂'' h₂' h₁'' hss hss1 hs2 h₁₂'
      h₁₂'' hlen₁ hlen₂ (hrank₀ (X.weylTwist h₂'') gs gs hs hs hss) IH).congr hμF hex m h₁ h₂ h₁₂
      hw₁ hw₂ hg₁ hg₂

end Cocycle

/-! ### The normalized composition law at the original data -/

section Final

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- Scalar values of an intertwiner transported along an equality of sources and of the
    corresponding Weyl pullbacks. -/
theorem scalarValue_eqNdrec_weylTwist {r : ℕ} {σ' : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D' : LocalSplitData (projection σ')} {w : Equiv.Perm (Fin r)} {g : σ'.Extension}
    {hg : projection σ' g = GeneralLinear.permutation r F w} {Y Y' : KPPrincipalSeriesCharacter σ' D' ε}
    (e : Y = Y') (J : KPPrincipalSeriesIntertwiner hn Y (Y.weylTwist hg))
    (v : letI := D'.topology; (Y'.principalSeries hn).obj) :
    (Y'.weylTwist hg).scalarValue hn
        ((Eq.ndrec (motive := fun B => KPPrincipalSeriesIntertwiner hn B (B.weylTwist hg)) J e) v) =
      KPPrincipalSeriesIntertwiner.scalarOp hn J (Y'.scalarValue hn v) := by
  subst e
  exact (KPPrincipalSeriesIntertwiner.scalarOp_scalarValue hn J v).symm

/-- Equal inducing data have the same scalar functions. -/
theorem exists_scalarValue_eq_of_eq {Y Y' : KPPrincipalSeriesCharacter σ D ε} (e : Y = Y')
    (v : letI := D.topology; (Y'.principalSeries hn).obj) :
    ∃ u : (letI := D.topology; (Y.principalSeries hn).obj), Y.scalarValue hn u = Y'.scalarValue hn v := by
  subst e
  exact ⟨v, rfl⟩

/-- At the identity parameters the twisted root characters are those of the datum. -/
theorem kpUnramifiedRootCharacters_one {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (X : KPPrincipalSeriesCharacter σ D ε) :
    kpUnramifiedRootCharacters hϖ X H c hA hσ 1 = kpRootPowerCharacter σ H c n hA hσ X.centralCharacter := by
  unfold kpUnramifiedRootCharacters
  beta_reduce
  rw [KPPrincipalSeriesCharacter.unramifiedTwist_one]

/-- The composition law of Theorem I.2.6, with all denominators cleared, at the original data,
    from the cocycle relation of the canonical scalar maps. -/
theorem eq_smul_comp_of_kpCanonicalCocycleAt {ϖ : Fˣ}
    {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
    {μF : @Measure F (borel F)} (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF) (m : ℝ)
    (P : KPPrincipalSeriesCharacter σ D ε) {w₁ w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂))
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    {μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂)) (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    (hμ₁₂ : IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂)
    {J₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₂)}
    {J₁ : KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂) ((P.weylTwist h₂).weylTwist h₁)}
    {J₁₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₁₂)}
    (hJ₂ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ h₂ μ₂ J₂)
    (hJ₁ : IsKPRegularizedIntertwinerAt hϖ hn (P.weylTwist h₂) H c hA hσ h₁ μ₁ J₁)
    (hJ₁₂ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ h₁₂ μ₁₂ J₁₂)
    (hcoc : KPCanonicalCocycleAt hμF hex m P h₁ h₂ h₁₂) :
    (kpIntertwiningNormalizingDenominator ϖ w₁
        (kpRootPowerCharacter σ H c n hA hσ (P.weylTwist h₂).centralCharacter) *
      kpIntertwiningNormalizingDenominator ϖ w₂ (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter) *
      kpIntertwiningNormalizationScale hn P H c hA hσ m (w₁ * w₂)) • J₁₂ =
    (kpIntertwiningNormalizingDenominator ϖ (w₁ * w₂)
        (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter) *
      kpIntertwiningNormalizationScale hn (P.weylTwist h₂) H c hA hσ m w₁ *
      kpIntertwiningNormalizationScale hn P H c hA hσ m w₂) •
      ((Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂)) J₁
        (P.weylTwist_mul h₁ h₂ h₁₂)).comp J₂) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨R₂, hR₂, rfl⟩ := hJ₂
  obtain ⟨R₁, hR₁, rfl⟩ := hJ₁
  obtain ⟨R₁₂, hR₁₂, rfl⟩ := hJ₁₂
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply (P.weylTwist h₁₂).scalarValue_injective hn
  funext x
  obtain ⟨u, hu⟩ := exists_scalarValue_eq_of_eq hn (P.unramifiedTwist_one hϖ) v
  have hcx := congrFun (hcoc 1 u) x
  have h1 : (fun i => (1 : Fin (s + 1) → ℂˣ) (w₂.symm i)) = 1 := rfl
  rw [h1, hu, kpUnramifiedRootCharacters_one H c hA hσ hϖ, kpUnramifiedRootCharacters_one H c hA hσ hϖ,
    ← scalarOp_eq_kpCanonicalScalarFamily hex P h₁₂ hμ₁₂ hR₁₂,
    ← scalarOp_eq_kpCanonicalScalarFamily hex P h₂ hμ₂ hR₂,
    ← scalarOp_eq_kpCanonicalScalarFamily hex (P.weylTwist h₂) h₁ hμ₁ hR₁] at hcx
  simp only [Pi.smul_apply, smul_eq_mul] at hcx
  rw [Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.smul_apply,
    KPPrincipalSeriesCharacter.scalarValue_smul_apply, KPPrincipalSeriesCharacter.scalarValue_smul_apply,
    scalarValue_eqRec_comp, kpUnramifiedIntertwinerAtOne, kpUnramifiedIntertwinerAtOne,
    kpUnramifiedIntertwinerAtOne, scalarValue_eqNdrec_weylTwist, scalarValue_eqNdrec_weylTwist,
    scalarValue_eqNdrec_weylTwist]
  exact hcx

/-- Kazhdan–Patterson, Theorem I.2.6, at a fixed cover: the Laurent continuation of the
    pole-cleared intertwiners and the relation for pairs of lifts of the same simple reflection
    imply the composition law of the normalized intertwiners, with all denominators cleared,
    for all pairs of permutations. -/
theorem kpNormalizedWeylIntertwiningAtCover_of_rankOne
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hrank : ∀ (ϖ : Fˣ) (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
      (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
      (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)
      (X : KPPrincipalSeriesCharacter σ D ε) (k k' : Fin (s + 1)), k.val + 1 = k'.val →
      ∀ (g₁ g₂ : σ.Extension)
        (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F (GeneralLinear.simpleReflection k k'))
        (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F (GeneralLinear.simpleReflection k k'))
        (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F
          (GeneralLinear.simpleReflection k k' * GeneralLinear.simpleReflection k k')),
        KPCanonicalCocycleAt hμF hex (μF (FML.ringOfIntegers F : Set F)).toReal X h₁ h₂ h₁₂) :
    KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ := by
  intro P w₁ w₂ g₁ g₂ h₁ h₂ h₁₂ ϖ hϖ μF hμF μ₁ μ₂ μ₁₂ hμ₁ hμ₂ hμ₁₂ Q J₂ J₁ J₁₂ hJ₂ hJ₁ hJ₁₂
    J₁' χ χ' d₁ d₂ d₁₂ m a₁ a₂ a₁₂
  have hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF :=
    fun X w g hg μ hμ => hrat X w g hg ϖ hϖ μ hμ.1
  exact eq_smul_comp_of_kpCanonicalCocycleAt hn H c hA hσ hμF hex m P h₁ h₂ h₁₂ hμ₁ hμ₂ hμ₁₂
    hJ₂ hJ₁ hJ₁₂ (kpCanonicalCocycleAt_of_rankOne hμF hex m (hrank ϖ hϖ μF hμF hex) P h₁ h₂ h₁₂)

end Final

end Langlands.KazhdanPatterson
