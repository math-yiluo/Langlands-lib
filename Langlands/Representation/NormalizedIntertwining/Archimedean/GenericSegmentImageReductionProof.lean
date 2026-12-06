import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReduction
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageOrdering
import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Group.GL.AdjacentMergeShape

/-!
# Reduction of the archimedean generic segment image to discrete series data

Proof of `GenericSegmentImageReductionStatement` (Mœglin–Waldspurger 1989, §I.11,
pp. 640–642, for `F = ℝ` and `F = ℂ`). See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Images of maps of `(𝔤, K)`-modules -/

section GK

variable {K : Type} [Group K] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  {U U' V W W' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρU : Representation ℂ K U} {πU : L →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}
  {ρW' : Representation ℂ K W'} {πW' : L →ₗ⁅ℂ⁆ Module.End ℂ W'}

/-- A nonzero map of `(𝔤, K)`-modules out of an irreducible one is injective. -/
theorem injective_of_isIrreducibleGKModule {A : V →ₗ[ℂ] W}
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners ρV πV ρW πW)
    (hirr : IsIrreducibleGKModule ρV πV) (hne : A ≠ 0) : Function.Injective A := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hA
  have hker := Langlands.Archimedean.isGKSubmodule_ker_of_intertwine hK hL
  rcases hirr.2 (LinearMap.ker A) hker.1 hker.2 with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exact absurd (LinearMap.ker_eq_top.mp h) hne

/-- If the image of `A` is isomorphic to an irreducible `(𝔤, K)`-module, then the kernel of
`A` is a maximal proper `(𝔤, K)`-submodule. -/
theorem hasIrreducibleImage_of_isIsomorphicToRange {A : U →ₗ[ℂ] W}
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners ρU πU ρW πW)
    (hirr : IsIrreducibleGKModule ρV πV) (h : IsIsomorphicToRange ρV πV ρW πW A) :
    HasIrreducibleImage ρU πU A := by
  obtain ⟨T, hT, hTinj, hrange⟩ := h
  rw [HarishChandraPair.mem_coefficientIntertwiners] at hA hT
  have hmemT (u : U) : ∃ v, T v = A u := by
    have hu : A u ∈ LinearMap.range T := hrange ▸ LinearMap.mem_range_self A u
    exact hu
  have hmemA (v : V) : ∃ u, A u = T v := by
    have hv : T v ∈ LinearMap.range A := hrange.symm ▸ LinearMap.mem_range_self T v
    exact hv
  have := hirr.1
  refine ⟨fun htop => ?_, fun R hR hle => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨u, hu⟩ := hmemA v
    have hAu : A u = 0 := by
      rw [LinearMap.ker_eq_top.mp htop, LinearMap.zero_apply]
    exact hv (hTinj (hu.symm.trans (hAu.trans T.map_zero.symm)))
  let R' : Submodule ℂ V := (R.map A).comap T
  have hR'K (k : K) (w : V) (hw : w ∈ R') : ρV k w ∈ R' := by
    obtain ⟨r, hr, hrw⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hw)
    refine Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨ρU k r, hR.1 k r hr, ?_⟩)
    rw [hA.1, hT.1, hrw]
  have hR'L (X : L) (w : V) (hw : w ∈ R') : πV X w ∈ R' := by
    obtain ⟨r, hr, hrw⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hw)
    refine Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨πU X r, hR.2 X r hr, ?_⟩)
    rw [hA.2, hT.2, hrw]
  rcases hirr.2 R' hR'K hR'L with hbot | htop
  · left
    refine le_antisymm (fun r hr => ?_) hle
    obtain ⟨v, hv⟩ := hmemT r
    have hvR' : v ∈ R' := Submodule.mem_comap.mpr (hv ▸ Submodule.mem_map_of_mem hr)
    rw [hbot, Submodule.mem_bot] at hvR'
    rw [LinearMap.mem_ker, ← hv, hvR', map_zero]
  · right
    refine eq_top_iff.mpr fun u _ => ?_
    obtain ⟨v, hv⟩ := hmemT u
    have hvR' : v ∈ R' := htop ▸ Submodule.mem_top
    obtain ⟨r, hr, hrv⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hvR')
    have hker : u - r ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, ← hv, ← hrv, sub_self]
    have hsum : u = (u - r) + r := (sub_add_cancel u r).symm
    rw [hsum]
    exact R.add_mem (hle hker) hr

/-- A commuting square `A' ∘ T₁ = T₂ ∘ A` with `T₁` onto and `T₂` a bijective map of
`(𝔤, K)`-modules carries an isomorphism of a `(𝔤, K)`-module with the image of `A'` to one
with the image of `A`. -/
theorem isIsomorphicToRange_of_square {A : U →ₗ[ℂ] W} {A' : U' →ₗ[ℂ] W'}
    (T₁ : U →ₗ[ℂ] U') (T₂ : W →ₗ[ℂ] W') (hT₁ : Function.Surjective T₁)
    (hT₂ : T₂ ∈ HarishChandraPair.coefficientIntertwiners ρW πW ρW' πW')
    (hT₂b : Function.Bijective T₂) (hsq : ∀ f, A' (T₁ f) = T₂ (A f))
    (h : IsIsomorphicToRange ρV πV ρW' πW' A') : IsIsomorphicToRange ρV πV ρW πW A := by
  obtain ⟨T, hT, hTinj, hrange⟩ := h
  rw [HarishChandraPair.mem_coefficientIntertwiners] at hT₂ hT
  let e : W ≃ₗ[ℂ] W' := LinearEquiv.ofBijective T₂ hT₂b
  have hsymm (w : W') : T₂ (e.symm w) = w := e.apply_symm_apply w
  refine ⟨e.symm.toLinearMap ∘ₗ T,
    HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k v => ?_, fun X v => ?_⟩, ?_, ?_⟩
  · apply e.injective
    change T₂ (e.symm (T (ρV k v))) = T₂ (ρW k (e.symm (T v)))
    rw [hT₂.1, hsymm, hsymm, hT.1]
  · apply e.injective
    change T₂ (e.symm (T (πV X v))) = T₂ (πW X (e.symm (T v)))
    rw [hT₂.2, hsymm, hsymm, hT.2]
  · exact e.symm.injective.comp hTinj
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      have hv : T v ∈ LinearMap.range A' := hrange ▸ LinearMap.mem_range_self T v
      obtain ⟨u', hu'⟩ := hv
      obtain ⟨u, rfl⟩ := hT₁ u'
      refine ⟨u, ?_⟩
      apply e.injective
      change T₂ (A u) = T₂ (e.symm (T v))
      rw [hsymm, ← hu', hsq]
    · rintro ⟨u, rfl⟩
      have hu : A' (T₁ u) ∈ LinearMap.range T := hrange.symm ▸ LinearMap.mem_range_self A' _
      obtain ⟨v, hv⟩ := hu
      refine ⟨v, ?_⟩
      apply e.injective
      change T₂ (e.symm (T v)) = T₂ (A u)
      rw [hsymm, hv, hsq]

end GK

/-! ### Maps into different presentations of one induced space -/

section Retarget

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F]

/-- The Lie algebra actions on two spaces of `K`-finite functions agree on a common
function. -/
theorem kFiniteLie_coe_congr {N : ℕ} (V₁ V₂ : Submodule ℂ (Langlands.GeneralLinear N F → ℂ))
    (hV₁ : ∀ f ∈ V₁, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hVK₁ : ∀ k ∈ unitaryCompact F N, ∀ f ∈ V₁,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ V₁)
    (hVX₁ : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ V₁, rightDerivative (matrixModel F N) X f ∈ V₁)
    (hV₂ : ∀ f ∈ V₂, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hVK₂ : ∀ k ∈ unitaryCompact F N, ∀ f ∈ V₂,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ V₂)
    (hVX₂ : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ V₂, rightDerivative (matrixModel F N) X f ∈ V₂)
    (x : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) (f₁ : kFiniteFunctions V₁ (unitaryCompact F N))
    (f₂ : kFiniteFunctions V₂ (unitaryCompact F N))
    (h : (f₁ : Langlands.GeneralLinear N F → ℂ) = f₂) :
    ((kFiniteLie V₁ hV₁ hVK₁ hVX₁ x f₁ : kFiniteFunctions V₁ (unitaryCompact F N)) :
        Langlands.GeneralLinear N F → ℂ) =
      (kFiniteLie V₂ hV₂ hVK₂ hVX₂ x f₂ : kFiniteFunctions V₂ (unitaryCompact F N)) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [kFiniteLie_tmul, kFiniteLie_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul, Submodule.coe_smul, kFiniteDerivative_apply_coe,
      kFiniteDerivative_apply_coe, h]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
      Submodule.coe_add, hx, hy]

variable {N : ℕ} {B₁ B₂ : BlockShape N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin N) F) V}
  {πV : (ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A map of `(𝔤, K)`-modules into `I(π₁, s₁)` whose values, as functions on `GL_N(F)`, lie
in `I(π₂, s₂)` is also a map of `(𝔤, K)`-modules into `I(π₂, s₂)`. -/
theorem exists_retarget {π₁ : Blocks F B₁} {s₁ : Fin B₁.length → ℂ} {π₂ : Blocks F B₂}
    {s₂ : Fin B₂.length → ℂ} (T : V →ₗ[ℂ] inducedKFinite π₁ s₁)
    (hT : T ∈ HarishChandraPair.coefficientIntertwiners ρ πV (inducedRep π₁ s₁)
      (inducedLie π₁ s₁))
    (hmem : ∀ v, (T v : Langlands.GeneralLinear N F → ℂ) ∈ inducedKFinite π₂ s₂) :
    ∃ T' : V →ₗ[ℂ] inducedKFinite π₂ s₂,
      T' ∈ HarishChandraPair.coefficientIntertwiners ρ πV (inducedRep π₂ s₂)
        (inducedLie π₂ s₂) ∧
      ∀ v, (T' v : Langlands.GeneralLinear N F → ℂ) = T v := by
  rw [HarishChandraPair.mem_coefficientIntertwiners] at hT
  refine ⟨((inducedKFinite π₁ s₁).subtype ∘ₗ T).codRestrict (inducedKFinite π₂ s₂) hmem,
    ?_, fun v => rfl⟩
  rw [HarishChandraPair.mem_coefficientIntertwiners]
  refine ⟨fun k v => Subtype.ext ?_, fun X v => Subtype.ext ?_⟩
  · change ((T (ρ k v) : inducedKFinite π₁ s₁) : Langlands.GeneralLinear N F → ℂ) = _
    rw [hT.1]
    rfl
  · change ((T (πV X v) : inducedKFinite π₁ s₁) : Langlands.GeneralLinear N F → ℂ) = _
    rw [hT.2]
    exact kFiniteLie_coe_congr (inducedSpace π₁ s₁) (inducedSpace π₂ s₂) (fun _ hf => hf.1)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
      (fun X _ hf => rightDerivative_mem_inducedSpace hf X) (fun _ hf => hf.1)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
      (fun X _ hf => rightDerivative_mem_inducedSpace hf X) X (T v) ⟨_, hmem v⟩ rfl

end Retarget

/-! ### Restriction of a family along a holomorphic parameter map -/

section Restriction

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {ι κ : Type} [Fintype ι]
  [Fintype κ] {π : Blocks F B} {π' : Blocks F B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- A value at `θ₀ t` of a family is a value at `t` of its restriction along a holomorphic
parameter map `θ₀`: compose a presentation regular at `θ₀ t` with `θ₀`. -/
theorem isValueAt_restrictedPresentation {IsP : MeromorphicFamily π π' θ θ' → Prop}
    {θ₀ : (κ → ℂ) → ι → ℂ} (hθ₀ : Differentiable ℂ θ₀) {t : κ → ℂ}
    {A : InducedMap π (θ (θ₀ t)) π' (θ' (θ₀ t))} (hA : IsValueAt IsP (θ₀ t) A) :
    IsValueAt (IsRestrictedPresentation IsP θ₀) t A := by
  obtain ⟨P, hP, hreg, rfl⟩ := hA
  let Q : MeromorphicFamily π π' (fun u => θ (θ₀ u)) (fun u => θ' (θ₀ u)) :=
    { den := fun u => P.den (θ₀ u)
      den_differentiable := P.den_differentiable.comp hθ₀
      den_ne_zero := ⟨t, hreg⟩
      chartNumerator := fun u => P.chartNumerator (θ₀ u)
      chartNumerator_differentiable := fun φ k m =>
        (P.chartNumerator_differentiable φ k m).comp hθ₀
      num := fun u => P.num (θ₀ u)
      chart := fun u f => P.chart (θ₀ u) f }
  refine ⟨Q, ⟨P, hP, hθ₀.continuous, ?_, fun u => rfl⟩, hreg, rfl⟩
  exact Langlands.Analysis.SeveralComplex.dense_ne_zero (P.den_differentiable.comp hθ₀)
    fun h => hreg (congrFun h t)

end Restriction

/-! ### The image of the full operator in the segment diagram -/

section Segment

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

set_option maxHeartbeats 1600000 in
/-- MW §I.11, p. 642, from Lemma I.8 (ii) at `t = 0`: the image of a value of the full
operator `N(σww', π', λ'(0))` is isomorphic to `I(J, 0)` when `I(J, 0)` is irreducible.
Affine restriction makes the full value a value of the restricted family `A₅`; the diagram
identities give the same image as the injective map `N_σ(0)`. -/
theorem segmentDiagram_isIsomorphicToRange (hD : DiscreteSeriesSegmentDiagramFor F S)
    (c : Fˣ) {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let τ := σ * segmentReversal k * w'
    IsIrreducibleGKModule (inducedRep J 0) (inducedLie J 0) →
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -1 < (lam' 0 j₁ - lam' 0 j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -1 < (μ 0 i - μ 0 j).re) →
    ∀ A, IsNormalizedValue S c (B := permutedShape S₀ w'⁻¹) τ π' (lam' 0) A →
      IsIsomorphicToRange (inducedRep J 0) (inducedLie J 0)
        (inducedRep (permutedBlocks τ π') (permutedParameter τ (lam' 0)))
        (inducedLie (permutedBlocks τ π') (permutedParameter τ (lam' 0))) A.1 := by
  intro μ S₀ π' lam' τ hirr ha hb hc A hA
  have hlam : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', μ, permutedParameter, segmentParameter]
    fun_prop
  have hDg := hD c m n k π hπ x J hJ σ w' 0
  obtain ⟨E, -, -, -, hdiag, h₁, h₂, h₃, h₄, h₅, hN, hpt⟩ := hDg ha hb hc
  obtain ⟨P₁, hP₁, hr₁⟩ := h₁
  obtain ⟨P₂, hP₂, hr₂⟩ := h₂
  obtain ⟨P₃, hP₃, hr₃⟩ := h₃
  obtain ⟨P₄, hP₄, hr₄⟩ := h₄
  obtain ⟨PN, hPN, hrN⟩ := hN
  have hA₅ := isValueAt_restrictedPresentation (θ := id) hlam (t := 0) hA
  obtain ⟨e₃, e₅, e₆⟩ := hdiag 0 ⟨P₁, hP₁, hr₁⟩ ⟨P₂, hP₂, hr₂⟩ ⟨P₃, hP₃, hr₃⟩
    ⟨P₄, hP₄, hr₄⟩ h₅ ⟨PN, hPN, hrN⟩ (P₁.value 0) (P₂.value 0) (P₃.value 0) (P₄.value 0) A
    (PN.value 0) ⟨P₁, hP₁, hr₁, rfl⟩ ⟨P₂, hP₂, hr₂, rfl⟩ ⟨P₃, hP₃, hr₃, rfl⟩
    ⟨P₄, hP₄, hr₄, rfl⟩ hA₅ ⟨PN, hPN, hrN, rfl⟩
  obtain ⟨hfwd, hbwd, hne⟩ := hpt (P₃.value 0) (PN.value 0) ⟨P₃, hP₃, hr₃, rfl⟩
    ⟨PN, hPN, hrN, rfl⟩
  have hinj : Function.Injective (PN.value 0).1 :=
    injective_of_isIrreducibleGKModule (PN.value 0).2 hirr fun h => hne (Subtype.ext h)
  have hto (h : inducedKFinite (B := segmentBlockShape n k) J 0) : ∃ f,
      ((PN.value 0).1 h : Langlands.GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
        (A.1 f : Langlands.GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) := by
    obtain ⟨f, hf⟩ := hbwd h
    exact ⟨f, (e₆ _ h (hf.trans (e₃ f))).trans (e₅ f).symm⟩
  have hfrom (f : inducedKFinite π' (lam' 0)) : ∃ h,
      ((PN.value 0).1 h : Langlands.GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
        (A.1 f : Langlands.GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) := by
    obtain ⟨h, hh⟩ := hfwd f
    exact ⟨h, (e₆ _ h (hh.trans (e₃ f))).trans (e₅ f).symm⟩
  obtain ⟨T, hT, hTcoe⟩ := exists_retarget (π₂ := permutedBlocks τ π')
    (s₂ := permutedParameter τ (lam' 0)) (PN.value 0).1 (PN.value 0).2 fun h => by
      obtain ⟨f, hf⟩ := hto h
      rw [hf]
      exact (A.1 f).2
  refine ⟨T, hT, fun h₁ h₂ hh => hinj (Subtype.ext ?_), ?_⟩
  · have h' := congrArg Subtype.val hh
    exact (hTcoe h₁).symm.trans (h'.trans (hTcoe h₂))
  · ext y
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨f, hf⟩ := hto h
      exact ⟨f, Subtype.ext ((hTcoe h).trans hf).symm⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨h, hh⟩ := hfrom f
      exact ⟨h, Subtype.ext ((hTcoe h).trans hh)⟩

end Segment

/-! ### Transport between the order of the copies and the order of the segments -/

section Flat

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

private theorem blockShape_heq {N M : ℕ} (h : N = M) {B : BlockShape N} {B' : BlockShape M}
    (hl : B.length = B'.length) (hs : ∀ i, B.size i = B'.size (Fin.cast hl i)) :
    HEq B B' := by
  subst M
  exact heq_of_eq (BlockShape.ext_of_size hl hs)

omit [MeasurableSpace F] in
private theorem blocks_heq {N M : ℕ} (h : N = M) {B : BlockShape N} {B' : BlockShape M}
    (hB : HEq B B') (hl : B.length = B'.length) {D : Blocks F B} {D' : Blocks F B'}
    (hD : ∀ i, HEq (D i) (D' (Fin.cast hl i))) : HEq D D' := by
  subst M
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (funext fun i => eq_of_heq (hD i))

private theorem finFunction_heq {N M : ℕ} (h : N = M) {α : Type*} {s : Fin N → α}
    {t : Fin M → α} (hst : ∀ i, s i = t (Fin.cast h i)) : HEq s t := by
  subst M
  exact heq_of_eq (funext hst)

private theorem finPermutation_heq {N M : ℕ} (h : N = M) {σ : Equiv.Perm (Fin N)}
    {τ : Equiv.Perm (Fin M)} (hστ : ∀ i, Fin.cast h (σ i) = τ (Fin.cast h i)) : HEq σ τ := by
  subst M
  exact heq_of_eq (Equiv.ext hστ)

/-- The image statement for a normalized operator is invariant under replacing all the data
by heterogeneously equal data. -/
private theorem isIsomorphicToRange_transport (c : Fˣ) {N M : ℕ} (h : N = M)
    {B C : BlockShape N} {B' C' : BlockShape M} {D : Blocks F B} {D' : Blocks F B'}
    {J : Blocks F C} {J' : Blocks F C'} {σ : Equiv.Perm (Fin B.length)}
    {σ' : Equiv.Perm (Fin B'.length)} {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    (hB : HEq B B') (hD : HEq D D') (hσ : HEq σ σ') (ht : HEq t t') (hC : HEq C C')
    (hJ : HEq J J') :
    IsIrreducibleGKModule (inducedRep J 0) (inducedLie J 0) →
    (IsIrreducibleGKModule (inducedRep J' 0) (inducedLie J' 0) →
      ∀ A', IsNormalizedValue S c σ' D' t' A' →
        IsIsomorphicToRange (inducedRep J' 0) (inducedLie J' 0)
          (inducedRep (permutedBlocks σ' D') (permutedParameter σ' t'))
          (inducedLie (permutedBlocks σ' D') (permutedParameter σ' t')) A'.1) →
    ∀ A, IsNormalizedValue S c σ D t A →
      IsIsomorphicToRange (inducedRep J 0) (inducedLie J 0)
        (inducedRep (permutedBlocks σ D) (permutedParameter σ t))
        (inducedLie (permutedBlocks σ D) (permutedParameter σ t)) A.1 := by
  subst M
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hJ
  exact fun hirr h => h hirr

/-- A discrete series block is tempered when the discrete blocks of `S` have exponents of
real part `0`. -/
theorem isTemperedBlock_of_exists_isDiscreteSeriesBlock
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0) {d : ℕ} {b : Block F d}
    (h : ∃ t : ℝ, IsDiscreteSeriesBlock S b t) : IsTemperedBlock S b := by
  obtain ⟨_, x, hx, hd, -⟩ := h
  refine ⟨[x], hx, fun y hy => ?_⟩
  rw [List.mem_singleton] at hy
  rw [hy]
  exact hS x hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The flattened operator for `π ⊗ ⋯ ⊗ π` at `(a + k - j + v_l)`: it is holomorphic, and the
image of its value is isomorphic to `J_1 × ⋯ × J_q` for blocks `J_l` realizing
`J(δ_l, v_l + a, v_l + a + k)`. -/
theorem flatUniform_isIsomorphicToRange (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hT : TemperedHolomorphyFor F S) (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hI : SegmentHeadProductIrreducibleFor F S) (c : Fˣ) {r : ℕ} (C : BlockShape r)
    (hr : 0 < r) (δ : Blocks F C) (v : Fin C.length → ℝ)
    (hδ : ∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t)
    (hv : Antitone v) (hvabs : ∀ l, |v l| < 1 / 2) (a : ℝ) (k : ℕ) :
    let B := BlockShape.uniform (k + 1) r hr
    let Cs : BlockRefinement B := fun _ => C
    let e := B.flattenBlockEquiv Cs
    let D : Blocks F (B.flatten Cs) := fun j => δ (e.symm j).2
    let t : Fin (B.flatten Cs).length → ℂ := fun j =>
      ((a + k - ((e.symm j).1 : ℕ) : ℝ) : ℂ) + ((v (e.symm j).2 : ℝ) : ℂ)
    let τ := refinedPermutation B Cs Fin.revPerm
    IsNormalizedHolomorphicAt S c τ D t ∧
      ∀ A, IsNormalizedValue S c τ D t A →
        ∀ J : ∀ l, Block F ((k + 1) * C.size l),
          (∀ l, IsSegmentQuotient (J l) (δ l) k (C.positive l) rfl (v l + a)) →
          IsIsomorphicToRange (inducedRep (B := scaledShape C (k + 1) k.succ_pos) J 0)
            (inducedLie (B := scaledShape C (k + 1) k.succ_pos) J 0)
            (inducedRep (permutedBlocks τ D) (permutedParameter τ t))
            (inducedLie (permutedBlocks τ D) (permutedParameter τ t)) A.1 := by
  rcases C with ⟨m, size, pos, hsum⟩
  subst r
  obtain ⟨n, rfl⟩ : ∃ n : Fin m → ℕ, size = fun l => n l + 1 :=
    ⟨fun l => size l - 1, funext fun l => (Nat.sub_add_cancel (pos l)).symm⟩
  intro B Cs e D t τ
  have hanti : Antitone fun j => (t j).re := by
    intro i j hij
    have h := antitone_copyExponents (k := k) _ hr a v hv hvabs hij
    simp only [t, Complex.add_re, Complex.ofReal_re]
    exact h
  refine ⟨?_, ?_⟩
  · refine (hT c _ (B.flatten Cs) D
      (fun j => ⟨(hδ _).1, isTemperedBlock_of_exists_isDiscreteSeriesBlock S hS (hδ _).2⟩) τ t
      fun ij hij => ?_).1
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    exact sub_nonneg.mpr (hanti hlt.le)
  intro A hA J hJ
  let C : BlockShape (∑ l, (n l + 1)) := ⟨m, fun l => n l + 1, pos, rfl⟩
  let K : Fin m → ℕ := fun _ => k
  let w' := segmentTranspose m k
  let x : Fin m → ℝ := fun l => v l + a
  let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (K i : ℝ) / 2 : ℝ) : ℂ)
  let Bδ := permutedShape (segmentShape n K) w'⁻¹
  let Dδ : Blocks F Bδ := permutedBlocks w'⁻¹ (segmentBlocks K δ)
  let τδ := w'⁻¹ * segmentReversal K * w'
  let tδ : Fin Bδ.length → ℂ :=
    permutedParameter (B := segmentShape n K) w'⁻¹ (segmentParameter K (μ 0))
  have hrank : (k + 1) * (∑ l, (n l + 1)) = ∑ l, (K l + 1) * (n l + 1) :=
    Finset.mul_sum ..
  have hlen : (B.flatten Cs).length = Bδ.length := repeatedFlatten_length (k := k) C hr
  let cst := Fin.cast hlen
  have hpos (j : Fin (B.flatten Cs).length) :
      (segmentPosition K).symm (w' (cst j)) = ⟨(e.symm j).2, (e.symm j).1⟩ := by
    obtain ⟨⟨c, l⟩, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact (congrArg (segmentPosition K).symm
      (segmentTranspose_copyPosition (m := m) (k := k) c l)).trans
        ((segmentPosition K).symm_apply_apply _)
  have hflat : HEq (B.flatten Cs) Bδ := by
    refine blockShape_heq hrank (B := B.flatten Cs) (B' := Bδ) hlen fun j => ?_
    change n (e.symm j).2 + 1 = n ((segmentPosition K).symm (w' (cst j))).1 + 1
    rw [hpos j]
  have hblocks : HEq D Dδ := by
    refine blocks_heq hrank hflat hlen (D := D) (D' := Dδ) fun j => ?_
    change HEq (δ (e.symm j).2) (δ ((segmentPosition K).symm (w' (cst j))).1)
    rw [hpos j]
  have hperm : HEq τ τδ :=
    finPermutation_heq hlen (σ := τ) (τ := τδ)
      fun j => (segmentTranspose_conjugate (k := k) C hr j).symm
  have hparams (j : Fin (B.flatten Cs).length) : t j = tδ (cst j) := by
    change ((a + k - ((e.symm j).1 : ℕ) : ℝ) : ℂ) + ((v (e.symm j).2 : ℝ) : ℂ) =
      segmentParameter K (μ 0) (w' (cst j))
    simp only [segmentParameter, hpos, μ, x, K, Pi.zero_apply, zero_add,
      ← Complex.ofReal_add]
    congr 1
    ring
  have htδ : Antitone fun j => (tδ j).re := by
    intro i j hij
    obtain ⟨i, rfl⟩ := (finCongr hlen).surjective i
    obtain ⟨j, rfl⟩ := (finCongr hlen).surjective j
    change (tδ (cst j)).re ≤ (tδ (cst i)).re
    rw [← hparams j, ← hparams i]
    exact hanti (show i ≤ j from hij)
  have ha (j₁ j₂ : Fin (∑ i, (K i + 1))) (h : j₁ < j₂) : -1 < (tδ j₁ - tδ j₂).re := by
    have h0 : 0 ≤ (tδ j₁ - tδ j₂).re := by
      rw [Complex.sub_re]
      exact sub_nonneg.mpr (htδ h.le)
    linarith
  have hb (l : Fin m) (c₁ c₂ : Fin (K l + 1)) (h : c₁ < c₂) :
      w'⁻¹ (segmentPosition K ⟨l, c₁⟩) < w'⁻¹ (segmentPosition K ⟨l, c₂⟩) :=
    segmentTranspose_symm_increasing l h
  have hc (i j : Fin m) (_ : i < j) : -1 < (μ 0 i - μ 0 j).re := by
    have hi := (abs_lt.mp (hvabs i)).1
    have hj := (abs_lt.mp (hvabs j)).2
    simp only [μ, x, K, Pi.zero_apply, zero_add, Complex.sub_re, Complex.ofReal_re]
    linarith
  let Jδ : Blocks F (segmentBlockShape n K) := fun l => J l
  have hH : HEq (scaledShape C (k + 1) k.succ_pos) (segmentBlockShape n K) :=
    blockShape_heq hrank rfl fun _ => rfl
  have hJJ : HEq J Jδ := blocks_heq hrank hH rfl (D := J) (D' := Jδ) fun _ => HEq.rfl
  have hirr := hI _ C δ v hδ hvabs a k J hJ
  have hseg := segmentDiagram_isIsomorphicToRange S hD c n K δ hδ x Jδ hJ w'⁻¹ w'
  exact isIsomorphicToRange_transport S c hrank hflat hblocks hperm
    (finFunction_heq hlen hparams) hH hJJ hirr (fun hirr' => hseg hirr' ha hb hc) A hA

end Flat

/-! ### The reduction -/

section Main

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

set_option maxHeartbeats 1600000 in
/-- MW §I.11, before the Proposition, for the data `S` of `F` whose discrete blocks have
exponents of real part `0`, from the five inputs. -/
theorem genericSegmentImageFor_of_inputs (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hT : TemperedHolomorphyFor F S) (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hI : SegmentHeadProductIrreducibleFor F S) (hE : SegmentQuotientExistenceFor F S)
    (hR : RefinedIntertwiningAtPointFor F S) : GenericSegmentImageFor F S := by
  intro c n π hπ _ _ C δ v hδ hv hvabs hIso a k
  obtain ⟨hflatHol, hflatRange⟩ :=
    flatUniform_isIsomorphicToRange S hS hT hD hI c C n.succ_pos δ v hδ hv hvabs a k
  have hRef := hR c ((k + 1) * (n + 1)) (BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
    (fun _ => π) (fun _ => C) (fun _ => δ) (fun _ => v) (fun _ => hπ) (fun _ j => (hδ j).1)
    (fun _ => hIso) Fin.revPerm (fun j => ((a + k - j : ℝ) : ℂ))
  obtain ⟨hhol, hvalues⟩ := hRef hflatHol
  have hJex : ∃ J : ∀ l, Block F ((k + 1) * C.size l),
      ∀ l, IsSegmentQuotient (J l) (δ l) k (C.positive l) rfl (v l + a) :=
    ⟨fun l => (hE _ (C.positive l) (δ l) (hδ l).1 (hδ l).2 k (v l + a)).choose,
      fun l => (hE _ (C.positive l) (δ l) (hδ l).1 (hδ l).2 k (v l + a)).choose_spec⟩
  refine ⟨hhol, hJex, fun A hA => ?_⟩
  obtain ⟨P, hP, hreg⟩ := hflatHol
  obtain ⟨T₁, T₂, -, hT₁b, hT₂, hT₂b, hsq⟩ := hvalues A (P.value _) hA ⟨P, hP, hreg, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := hJex
  exact ⟨hasIrreducibleImage_of_isIsomorphicToRange A.2 (hI _ C δ v hδ hvabs a k J₀ hJ₀)
      (isIsomorphicToRange_of_square T₁ T₂ hT₁b.2 hT₂ hT₂b hsq
        (hflatRange (P.value _) ⟨P, hP, hreg, rfl⟩ J₀ hJ₀)),
    fun J hJ => isIsomorphicToRange_of_square T₁ T₂ hT₁b.2 hT₂ hT₂b hsq
      (hflatRange (P.value _) ⟨P, hP, hreg, rfl⟩ J hJ)⟩

end Main

/-- MW §I.11, before the Proposition, for `GL_N(ℝ)` and `GL_N(ℂ)`, from holomorphy for
tempered blocks, the discrete series segment diagram, irreducibility of the products of
segment quotients, their existence, and pointwise compatibility with induction in stages. -/
theorem genericSegmentImageReduction : GenericSegmentImageReductionStatement := by
  intro hT hD hI hE hR
  exact ⟨genericSegmentImageFor_of_inputs realParameterSystem (fun _ hx => hx.1) hT.1 hD.1
      hI.1 hE.1 hR.1,
    genericSegmentImageFor_of_inputs complexParameterSystem (fun _ hx => hx) hT.2 hD.2 hI.2
      hE.2 hR.2⟩

end Langlands.NormalizedIntertwining.Archimedean
