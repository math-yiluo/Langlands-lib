import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReductionStatement
import Langlands.BaseChange.DeterminantWindowOrbit
import Langlands.BaseChange.EllipticNormCriterion
import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Representation.Classification.BlockTensorLpProof
import Langlands.Topology.LocallyProfiniteProof
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction

/-!
# Elliptic matching of supercuspidal coefficients from three analytic statements: proof

The proof of `SupercuspidalCoefficientEllipticMatchingReductionStatement`: the
cut-off coefficients of the three premises, Schur orthogonality for the twisted traces, the Weil
formula of the compatible quotient measures for the (twisted) orbital integrals, and the
comparison of window volumes of associated centralizers. See the paired Markdown.
-/

noncomputable section

open scoped Topology

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW

section Helpers

/-- A coefficient `x ↦ λ(τ(x)⁻¹ v)` of the contragredient is locally constant: it is right
invariant under the open stabilizer of the smooth form `λ`. -/
theorem isLocallyConstant_smoothDual_coefficient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G W) (ℓ : SmoothDual τ) (v : W) :
    IsLocallyConstant fun x : G => (ℓ : Module.Dual ℂ W) (τ x⁻¹ v) := by
  obtain ⟨K, hK⟩ := ℓ.property
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hmem : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ K := by
    have hc : Continuous fun y : G => x⁻¹ * y := continuous_const.mul continuous_id
    have hx : x⁻¹ * x ∈ (K : Set G) := by simp
    exact hc.continuousAt.preimage_mem_nhds (K.isOpen.mem_nhds hx)
  filter_upwards [hmem] with y hy
  have hfix : τ.dual (x⁻¹ * y) (ℓ : Module.Dual ℂ W) = ℓ := hK ⟨x⁻¹ * y, hy⟩
  calc (ℓ : Module.Dual ℂ W) (τ y⁻¹ v)
      = (τ.dual (x⁻¹ * y) (ℓ : Module.Dual ℂ W)) (τ x⁻¹ v) := by
        rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
          ← Module.End.mul_apply, ← map_mul]
        congr 2
        group
    _ = (ℓ : Module.Dual ℂ W) (τ x⁻¹ v) := by rw [hfix]

/-- In a locally profinite group, every open subgroup contains a compact open subgroup. -/
theorem exists_compact_openSubgroup_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (K : OpenSubgroup G) : ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K := by
  obtain ⟨H, hHc, hHK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 (K : Set G) (K.isOpen.mem_nhds K.one_mem)
  exact ⟨H, hHc, fun x hx => hHK hx⟩

/-- A nonzero smooth representation of a locally profinite group has a smooth linear form and a
vector with nonzero pairing. -/
theorem exists_smoothDual_apply_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W) (hτ : IsSmooth τ)
    (hirr : τ.IsIrreducible) : ∃ (ℓ : SmoothDual τ) (u : W), (ℓ : Module.Dual ℂ W) u ≠ 0 := by
  have : IsSimpleModule (MonoidAlgebra ℂ G) τ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule τ).mp hirr
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  obtain ⟨ℓ, hℓ⟩ := exists_smoothDual_pairing_ne_zero_of_ne_zero τ hτ
    exists_compact_openSubgroup_le u hu
  exact ⟨ℓ, u, hℓ⟩

/-- If the integrated action of `φ` is the rank-one operator `u ↦ d λ(u) w`, the twisted trace
`tr(ρ(φ) ∘ B)` is `d λ(B w)`. -/
theorem twistedDistribution_eq_of_integratedAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (B : Module.End ℂ V) (φ : SchwartzBruhat G) (d : ℂ)
    (ℓ : Module.Dual ℂ V) (w : V)
    (h : ∀ u, Hecke.integratedAction μ ρ hρ.1 φ u = (d * ℓ u) • w) :
    twistedDistribution μ ρ hρ B φ = d * ℓ (B w) := by
  rw [twistedDistribution_apply]
  have heq : (⟨(Character.finiteRankIntegratedAction μ ρ hρ φ).val.comp B,
      (Character.finiteRankIntegratedAction μ ρ hρ φ).property.comp_right B⟩ :
        finiteRankEnd V) = FiniteRankEnd.rankOne (d • ℓ.comp B) w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [FiniteRankEnd.rankOne_apply, LinearMap.comp_apply, Character.finiteRankIntegratedAction_coe,
      h]
    simp
  rw [heq, FiniteRankEnd.trace_rankOne]
  simp

end Helpers

section BaseField

variable {F : Type u} [Field F]

/-- With `σ = 1` and `l = 1`, every element is associated with itself. -/
theorem isNormAssociated_one {n : ℕ} (γ : GeneralLinear n F) :
    IsNormAssociated (1 : F ≃ₐ[F] F) 1 γ γ := by
  refine ⟨1, ?_⟩
  have hn : cyclicNorm (1 : F ≃ₐ[F] F) 1 γ = γ := by
    simp [cyclicNorm, entrywiseAut_one_apply]
  have hb : baseChange F F n γ = γ := by
    ext i j
    simp [baseChange_apply_apply]
  rw [hn, hb]
  group

end BaseField

section Reduction

/-- **Elliptic matching of supercuspidal coefficients from three analytic statements.** -/
theorem supercuspidalCoefficientEllipticMatchingReduction :
    SupercuspidalCoefficientEllipticMatchingReductionStatement.{u, v, uV, uW} := by
  classical
  intro h1E h1F h2E h2F h3E h3F F _ _ _ _ _ E _ _ _ _ _ σ l n hE hn
  let : Module.Finite F E := hE.1
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro W _ _ τ hτ hτirr A V _ _ π hπ hπirr c hc hchar μF _ μE _
  have hl : Module.finrank F E = l := hE.2.1
  have hl0 : 0 < l := hE.pos
  have hnl : 0 < n * l := Nat.mul_pos hn hl0
  -- smooth forms and vectors with nonzero pairings
  obtain ⟨ℓ, u₀, hℓu₀⟩ := exists_smoothDual_apply_ne_zero τ hτ.1.1 hτirr
  let v : W := A.symm u₀
  have hAv : A.toLinearMap v = u₀ := A.apply_symm_apply u₀
  obtain ⟨ℓ', w, hℓ'w⟩ := exists_smoothDual_apply_ne_zero π hπ.1.1 hπirr
  -- the cut-off coefficients
  obtain ⟨φ, hφ, hφcusp⟩ :=
    h1E F E n hn τ hτ (n * l) (fun _ => 1) (IsLocallyConstant.const 1) v ℓ
  have hφ' : ∀ x, φ x = determinantWindow F (n * l) x * (ℓ : Module.Dual ℂ W) (τ x⁻¹ v) := by
    intro x; rw [hφ x, mul_one]
  obtain ⟨f₁, hf₁, -⟩ :=
    h1F F F n hn π hπ (n * 1) (fun _ => 1) (IsLocallyConstant.const 1) w ℓ'
  have hf₁' : ∀ x, f₁ x = determinantWindow F (n * 1) x * (ℓ' : Module.Dual ℂ V) (π x⁻¹ w) := by
    intro x; rw [hf₁ x, mul_one]
  -- the twisted traces, by Schur orthogonality
  obtain ⟨dE, hdE, hSE⟩ := h2E F E n hn τ hτ hτirr μE
  obtain ⟨dF, hdF, hSF⟩ := h2F F F n hn π hπ hπirr μF
  let AF := sigmaIntertwinerOne n π
  have hTE : twistedDistribution μE τ hτ.1 A.toLinearMap φ = dE * (ℓ : Module.Dual ℂ W) u₀ := by
    rw [twistedDistribution_eq_of_integratedAction μE τ hτ.1 _ φ dE ℓ v
      (hSE v ℓ φ (fun x => by rw [hφ' x, hl])), hAv]
  have hTF : twistedDistribution μF π hπ.1 AF.toLinearMap f₁ = dF * (ℓ' : Module.Dual ℂ V) w := by
    rw [twistedDistribution_eq_of_integratedAction μF π hπ.1 _ f₁ dF ℓ' w
      (hSF w ℓ' f₁ (fun x => by rw [hf₁' x, Module.finrank_self]))]
    rfl
  set TE := twistedDistribution μE τ hτ.1 A.toLinearMap φ with hTEdef
  set TF := twistedDistribution μF π hπ.1 AF.toLinearMap f₁ with hTFdef
  have hTE0 : TE ≠ 0 := by rw [hTE]; exact mul_ne_zero hdE hℓu₀
  have hTF0 : TF ≠ 0 := by rw [hTF]; exact mul_ne_zero hdF hℓ'w
  -- the norm subgroup and the final test function on `GL_n(F)`
  let H : Subgroup Fˣ := (Units.map (Algebra.norm F : E →* F)).range
  have hHopen : IsOpen (H : Set Fˣ) := hE.normRange_isOpen_finiteIndex.1
  have hHclosed : IsClosed (H : Set Fˣ) := Subgroup.isClosed_of_isOpen H hHopen
  let κ : ℂ := c * TE / TF
  let ψ : Fˣ → ℂ := fun y => if y ∈ H then κ else 0
  have hψ : IsLocallyConstant ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    by_cases hy : y ∈ H
    · filter_upwards [hHopen.mem_nhds hy] with y' hy'
      have hy'' : y' ∈ H := hy'
      simp only [ψ, hy, hy'', ↓reduceIte]
    · filter_upwards [hHclosed.isOpen_compl.mem_nhds hy] with y' hy'
      have hy'' : y' ∉ H := hy'
      simp only [ψ, hy, hy'', ↓reduceIte]
  obtain ⟨f, hf, hfcusp⟩ := h1F F F n hn π hπ (n * l) ψ hψ w ℓ'
  refine ⟨φ, f, hφcusp, hfcusp, ?_, ?_, ?_⟩
  · -- vanishing at the regular elliptic non-norms
    intro γ hγ hnn
    have hdet : GeneralLinear.determinant γ ∉ H := fun h =>
      hnn ((ellipticNormCriterion F E σ l n hE γ hγ).mpr h)
    rw [hf γ]
    simp only [ψ, hdet, ↓reduceIte, mul_zero, zero_mul]
  · -- concordance at the elliptic associated pairs
    intro δ γ hassoc hell μδ _ _ μγ _ _ νδ νγ hνδ hνγ hμ
    obtain ⟨a, ha, hta⟩ := hchar δ γ hassoc hell
    -- coefficients
    let cE : GeneralLinear n E → ℂ := fun y => (ℓ : Module.Dual ℂ W) (τ y⁻¹ v)
    have hcE : Continuous cE := (isLocallyConstant_smoothDual_coefficient τ ℓ v).continuous
    let cF : GeneralLinear n F → ℂ := fun y => (ℓ' : Module.Dual ℂ V) (π y⁻¹ w)
    have hcF : Continuous cF := (isLocallyConstant_smoothDual_coefficient π ℓ' w).continuous
    have hθ : Continuous (entrywiseAut σ n) := continuous_entrywiseAut_of_isModuleTopology σ n
    -- the twisted side
    have P3E := h3E F E σ l n hE hn τ hτ hτirr A μE v ℓ φ hφ' δ γ hassoc hell (c * a) hta
    let zE : sigmaCentralizer σ n δ :=
      ⟨baseChange F E n (GeneralLinear.scalar (uniformizerUnit F)),
        baseChange_scalar_mem_sigmaCentralizer σ δ (uniformizerUnit F)⟩
    have hzE : determinantNormOrder F (zE : GeneralLinear n E) = ((n * l : ℕ) : ℤ) := by
      rw [← hl]; exact determinantNormOrder_baseChange_scalar_uniformizer
    have hE_id := mul_twistedOrbitalIntegral_eq (F := F) (entrywiseAut σ n) hθ δ μδ μE νδ hνδ
      (n * l) zE hzE cE hcE P3E.1 (fun y => determinantWindow F (n * l) y * 1)
      (fun x => by rw [determinantWindow_twistedConj]) φ (fun y => by rw [hφ y])
    rw [P3E.2] at hE_id
    -- the ordinary side
    have hta' : HasTwistedCharacterValue π hπ.1 AF.symm.toLinearMap γ⁻¹ a := by
      have h1 : AF.symm.toLinearMap = 1 := rfl
      rw [h1, hasTwistedCharacterValue_one_iff]
      exact ha
    have P3F := h3F F F 1 1 n (isCyclicAlgebra_one (F := F)) hn π hπ hπirr AF μF w ℓ' f₁ hf₁' γ γ
      (isNormAssociated_one γ) hell a hta'
    have hgF : (fun x : GeneralLinear n F => determinantWindow F (n * 1) x *
        (ℓ' : Module.Dual ℂ V) (π (x⁻¹ * γ * entrywiseAut (1 : F ≃ₐ[F] F) n x)⁻¹ w)) =
        fun x => determinantWindow F (n * 1) x * cF (x⁻¹ * γ * MonoidHom.id _ x) := by
      funext x
      rw [entrywiseAut_one_apply, MonoidHom.id_apply]
    have hcsF := P3F.1
    rw [hgF] at hcsF
    have hIF := P3F.2
    rw [hgF] at hIF
    let zF : glCentralizer γ :=
      ⟨GeneralLinear.scalar (uniformizerUnit F), scalar_mem_glCentralizer γ (uniformizerUnit F)⟩
    have hzF : determinantNormOrder F (zF : GeneralLinear n F) = ((n * 1 : ℕ) : ℤ) :=
      determinantNormOrder_scalar_uniformizer
    have hdetconj : ∀ x : GeneralLinear n F,
        GeneralLinear.determinant (x⁻¹ * γ * MonoidHom.id _ x) = GeneralLinear.determinant γ := by
      intro x
      rw [MonoidHom.id_apply, map_mul, map_mul, map_inv, mul_comm _ (GeneralLinear.determinant x),
        ← mul_assoc, mul_inv_cancel, one_mul]
    have hF_id := mul_twistedOrbitalIntegral_eq (F := F) (MonoidHom.id (GeneralLinear n F))
      continuous_id γ μγ μF νγ hνγ (n * 1) zF hzF cF hcF hcsF
      (fun y => determinantWindow F (n * l) y * ψ (GeneralLinear.determinant y))
      (fun x => by rw [hdetconj x, MonoidHom.id_apply, determinantWindow_conj])
      f (fun y => by rw [hf y])
    rw [hIF] at hF_id
    -- comparison of the constants
    have hC := integral_determinantWindow_associated (F := F) σ l hl hl0 δ γ μδ μγ hμ
    have hnorm : Algebra.norm F ((GeneralLinear.determinant δ : Eˣ) : E) =
        ((GeneralLinear.determinant γ : Fˣ) : F) := hassoc.norm_determinant_eq hE
    have hbw : determinantWindow F (n * l) δ = determinantWindow F (n * l) γ := by
      rw [determinantWindow_eq_ite, determinantWindow_eq_ite, determinantNormOrder_self]
      simp only [determinantNormOrder, hnorm]
    have hγH : GeneralLinear.determinant γ ∈ H :=
      (ellipticNormCriterion F E σ l n hE γ hell).mp ⟨δ, hassoc⟩
    have hψγ : ψ (GeneralLinear.determinant γ) = κ := by
      simp only [ψ, hγH, ↓reduceIte]
    -- nonvanishing of the window volume of the σ-centralizer
    obtain ⟨φ₂, hφ₂, -⟩ :=
      h1E F E n hn τ hτ (n * l) (fun _ => 1) (IsLocallyConstant.const 1) (τ δ u₀) ℓ
    have P3E₂ := h3E F E σ l n hE hn τ hτ hτirr A μE (τ δ u₀) ℓ φ₂
      (fun x => by rw [hφ₂ x, mul_one]) δ γ hassoc hell (c * a) hta
    have hC0 : (∫ t : sigmaCentralizer σ n δ,
        determinantWindow F (n * l) (t : GeneralLinear n E) ∂μδ) ≠ 0 := by
      refine integral_determinantWindow_subgroup_ne_zero (F := F) (sigmaCentralizer σ n δ)
        (isClosed_twistedCentralizer (entrywiseAut σ n) hθ δ) μδ (n * l) hnl _ P3E₂.1 ?_
      intro t ht
      have hts : (t : GeneralLinear n E)⁻¹ * δ * entrywiseAut σ n (t : GeneralLinear n E) = δ :=
        t.property
      rw [hts]
      have hδu : (ℓ : Module.Dual ℂ W) (τ δ⁻¹ (τ δ u₀)) = (ℓ : Module.Dual ℂ W) u₀ := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hδu]
      exact mul_ne_zero ht hℓu₀
    -- conclusion
    change sigmaOrbitalIntegral σ n δ νδ φ = orbitalIntegral γ νγ f
    apply mul_left_cancel₀ hC0
    rw [hE_id, hC, hF_id, hψγ, ← hbw]
    simp only [κ]
    field_simp
    ring
  · exact hTE0

end Reduction

end Langlands.BaseChange
