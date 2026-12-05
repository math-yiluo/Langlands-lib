import Langlands.Global.AdelicEisensteinRegularizedPairingDefinedStatement
import Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionStatement
import Langlands.Global.AdelicTwistedPairingConeEdgeCoweights
import Langlands.Global.AdelicRegularizedTruncatedInnerProductRegularValue
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductRegularValue
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Definedness of the regularized Levi pairing from nondegenerate exponents -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

section CentralTwist

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δf" => simpleFinset ν hG hi
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

set_option maxHeartbeats 1000000 in
/-- Nonvanishing of the paired exponents on the coweights in `𝔞_R^Q` for every `R ⊆ Q`
allows one twist factoring through `𝔞_Q` to avoid all the hyperplanes of `I_Q`. -/
theorem exists_centralTwist_mem_qRegularSet {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (k k' : Idx → ℕ)
    (lam : ∀ R : Idx, Fin (k R) → ComplexCharacterParameter F ((𝓕).P R))
    (lam' : ∀ R : Idx, Fin (k' R) → ComplexCharacterParameter F ((𝓕).P R))
    (hNonzero : ∀ R, R ≤ Q[SQ] → ∀ (r : Fin (k R)) (r' : Fin (k' R)) (α : Roots),
      α ∈ SQ → α ∉ R.1 →
      ∀ H : V T, (∀ β ∈ R.1, eval T β H = 0) →
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H = 0 →
        (∀ β ∈ SQ, β ∉ R.1 → eval T β H = if β = α then 1 else 0) →
        relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) R
          (lam R r) (lam' R r') H ≠ 0) :
    ∃ ξ : V T →ₗ[ℝ] ℂ,
      (∀ v, ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ v) ∧
      ∀ SR : ↥SQ.powerset, ξ ∈ qRegularSet hG hi hν D SR.1
        ((Finset.mem_powerset.mp SR.2).trans hSQ) SQ k k' lam lam' := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  let hyperplanes (SR : ↥SQ.powerset) := qHyperplanes hG hi hν D SR.1
    ((Finset.mem_powerset.mp SR.2).trans hSQ) SQ k k' lam lam'
  let H := SQ.powerset.attach.biUnion hyperplanes
  have hH : ∀ h ∈ H, h.1 ≠ 0 := by
    intro h hh
    obtain ⟨SR, -, hSR⟩ := Finset.mem_biUnion.mp hh
    exact qHyperplanes_fst_ne_zero hG hi hν D SR.1
      ((Finset.mem_powerset.mp SR.2).trans hSQ) SQ k k' lam lam' hSR
  obtain ⟨ω, hω⟩ := ArthurTruncation.exists_forall_apply_ne H hH
  let p := ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
  have hSQΔ := (Finset.coe_subset.mpr hSQ).trans (coe_simpleFinset_subset hG hi)
  refine ⟨ω.comp p, ?_, ?_⟩
  · intro v
    change ω (p (p v)) = ω (p v)
    exact congrArg ω (ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ
      (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hSQΔ v))
  · intro SR
    have hRQ : SR.1 ⊆ SQ := Finset.mem_powerset.mp SR.2
    have hSR : SR.1 ⊆ Δf := hRQ.trans hSQ
    apply mem_qRegularSet_of_forall_ne hG hi hν D SR.1 hSR SQ k k' lam lam'
    intro h hh
    have hne := hω h (Finset.mem_biUnion.mpr ⟨SR, Finset.mem_attach _ _, hh⟩)
    obtain ⟨⟨⟨κ, κ'⟩, j⟩, hjκ, rfl⟩ := Finset.mem_image.mp hh
    let edge := coneEdge hG hi hν D SR.1 hSR SQ j
    let v := ArthurRelative.splitCoordinateVector hG hi ν D SR.1 Δf
      (coe_simpleFinset_subset hG hi) edge
    change ω (p v) ≠ -(twistedPairingConeExponent hG hi hν D SR.1 0
      (κ + parameterConj F _ κ' - (2 : ℂ) • halfModulusParameter F _) edge)
    by_cases hj : j.1 ∈ SQ
    · have hlabels := Finset.mem_product.mp (Finset.mem_product.mp hjκ).1
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hlabels.1
      obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hlabels.2
      have hR : Q[SR.1] ≤ Q[SQ] := Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
      have hRval : (Q[SR.1]).1 = (SR.1 : Set Roots) := finsetIndex_val_eq hG hi hν hSR
      have hjR : j.1 ∉ (Q[SR.1]).1 := by
        rw [hRval]
        exact (Finset.mem_sdiff.mp j.2).2
      obtain ⟨hroot, hproj, hdual⟩ :=
        neg_splitCoordinateVector_coneEdge_coweight hG hi hν D hSR hRQ hSQ j hj
      change p (-v) = 0 at hproj
      have hv : p v = 0 := by simpa only [map_neg, neg_eq_zero] using hproj
      have hnonzero := hNonzero _ hR r r' j.1 hj hjR (-v) (by rwa [hRval]) hproj (by rwa [hRval])
      rw [map_neg] at hnonzero
      rw [hv, map_zero,
        twistedPairingConeExponent_zero_eq_relativeTruncatedInnerProductExponent hG hi hν D hSR
          (lam _ r) (lam' _ r') edge hv]
      exact fun he => hnonzero he.symm
    · have hv : p v = v :=
        levelProjection_splitCoordinateVector_coneEdge_eq_self hG hi hν D hSR hSQ j hj
      rw [hv]
      exact hne

end CentralTwist

set_option maxHeartbeats 2000000 in
/-- Formula (11) and the nondegeneracy of the paired relative Eisenstein exponents imply the
definedness step of Lapid's Proposition 5. -/
theorem eisensteinRegularizedPairingDefined_of_exponentGeneralPosition
    (h11 : RelativeTruncatedInnerProductPolyExpStatement)
    (hGP : RelativeEisensteinExponentGeneralPositionStatement) :
    EisensteinRegularizedPairingDefinedStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D hρ K hKmax hK₀ hK hKpos N d rho hsmooth hcalc hrho
    Kinf SQ S₁ S₂ h₁ h₂ hne J L₁ L₂ hL₁ hL₂ ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁
    t₂ E₂ D₂ hD₂ hmer₂ hreg₂ haut₂ n₁ n₂ e₁ e₂ Y
  obtain ⟨Z, hZc, hZd, hZ⟩ := hGP F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth
    hcalc hrho SQ S₁ S₂ h₁ h₂ hne ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁ t₂ E₂ D₂ hD₂
    hmer₂ hreg₂ haut₂ n₁ n₂ e₁ e₂
  obtain ⟨m, c, hc, hcspan, μ₁, hμ₁, s, hs, hCc⟩ := exists_normOneCentreCoordinates (F := F) hG hi
  let : μ₁.IsHaarMeasure := hμ₁
  obtain ⟨c₁, hI⟩ := exists_regularizedTruncatedInnerProduct_of_qRegularSet hG hi hν D hρ
    hKmax hK₀ hK hKpos rho hsmooth hrho μ₁ h11 relativeTruncationRapidDecay
  obtain ⟨c₂, hL⟩ := exists_hasRegularizedLeviTruncatedInnerProduct_of_regularValue hG hi hν D
    hK₀ hρ relativeTruncationRapidDecay hKmax hK hKpos rho hsmooth hrho hc hcspan μ₁ s hs hCc
  have hY : Y ∩ (Z ∪ Yᶜ) = Y ∩ Z := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun ⟨hy, h⟩ => ⟨hy, h.resolve_right (not_not_intro hy)⟩,
      fun ⟨hy, hz⟩ => ⟨hy, Or.inl hz⟩⟩
  refine ⟨Z ∪ Yᶜ, hY ▸ hZc, ?_, fun _ _ => ⟨max c₁ c₂, ?_⟩⟩
  · apply hZd.trans
    apply closure_mono
    intro y hy
    exact ⟨hy.1, fun h => h.elim hy.2 (fun hc' => hc' hy.1)⟩
  · intro y _ hy hyD₁ hyD₂ μM hμM n e β hβc hβs x₁ x₂ hx₁ hx₂ Tp hTp
    have hyY : y ∈ Y := by
      by_contra hyY
      exact hy (Or.inr hyY)
    obtain ⟨k, k', lam, lam', f, f', degree, hf, hf', hct, hct', hNonzero⟩ :=
      hZ y hyY (fun hz => hy (Or.inl hz))
    have hSQ := Finset.mem_powerset.mp SQ.2
    obtain ⟨ξ, hξ, hreg⟩ :=
      exists_centralTwist_mem_qRegularSet hG hi hν D hSQ k k' lam lam' hNonzero
    have hφ := haut₁ (e₁ y.1) hyD₁
    have hψ := haut₂ (e₂ y.2) hyD₂
    obtain ⟨u, hu⟩ := hI hSQ hφ hψ k k' lam lam' f f' degree hf hf' hct hct' ξ hreg Tp
      (fun α hα => (le_max_left c₁ c₂).trans_lt (hTp α hα))
    obtain ⟨v, hv⟩ := hL SQ hφ hψ μM hμM e β hβc hβs x₁ x₂ hx₁ hx₂ Tp
      (fun α hα => (le_max_right c₁ c₂).trans_lt (hTp α hα)) hu
    exact ⟨v, hasRegularizedLeviTruncatedInnerProduct_zero_of_centralTwist hG hi hν D hK₀ hρ
      hSQ μM Tp e β x₁ x₂ _ _ hξ hv⟩

end Langlands.Global
