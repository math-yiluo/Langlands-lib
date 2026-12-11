import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.InductionStatementProof
import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication of the compact picture by continuous functions on `K`
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set

universe u v w

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

section Bilinear

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℂ V₂] [NormedAddCommGroup V₃] [NormedSpace ℂ V₃]

/-- **The product rule for difference quotients**: if the difference quotients of `a` at `0`
tend to `a'` and those of `b` tend to `b'`, then those of `t ↦ B (a t) (b t)` tend to
`B a' b₀ + B a₀ b'`, for a bounded bilinear map `B`. -/
theorem tendsto_slope_bilinear (B : V₁ →L[ℂ] V₂ →L[ℂ] V₃) {a : ℝ → V₁} {b : ℝ → V₂}
    {a₀ a' : V₁} {b₀ b' : V₂}
    (ha : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (a t - a₀)) (𝓝[≠] 0) (𝓝 a'))
    (hb : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (b t - b₀)) (𝓝[≠] 0) (𝓝 b')) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (B (a t) (b t) - B a₀ b₀)) (𝓝[≠] 0)
      (𝓝 (B a' b₀ + B a₀ b')) := by
  have hb0 : Tendsto b (𝓝[≠] 0) (𝓝 b₀) := by
    have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := hc.smul hb
    rw [Complex.ofReal_zero, zero_smul] at h1
    have h2 := (tendsto_const_nhds (x := b₀)).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht', Complex.ofReal_one, one_smul,
      add_sub_cancel]
  have h3 : Tendsto (fun t : ℝ => B (((t⁻¹ : ℝ) : ℂ) • (a t - a₀)) (b t)) (𝓝[≠] 0)
      (𝓝 (B a' b₀)) :=
    (B.continuous₂.tendsto (a', b₀)).comp (ha.prodMk_nhds hb0)
  have h4 : Tendsto (fun t : ℝ => B a₀ (((t⁻¹ : ℝ) : ℂ) • (b t - b₀))) (𝓝[≠] 0)
      (𝓝 (B a₀ b')) :=
    ((B a₀).continuous.tendsto b').comp hb
  refine (h3.add h4).congr fun t => ?_
  simp only [map_smul, map_sub, smul_apply, sub_apply,
    smul_sub]
  abel

end Bilinear

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

/-! ### Multiplication operators on `L²(K, σ.Space)` -/

/-- **Multiplication by continuous functions on `K`**: `h ↦ (f ↦ h f)` as a bounded bilinear
map `C(K) × L²(K, σ.Space) → L²(K, σ.Space)`; the operator norm of multiplication by `h` is at
most the sup norm of `h`. -/
def compactMul : C(R.maximalCompact, ℂ) →L[ℂ]
    Lp σ.Space 2 R.maximalCompactHaar →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] σ.Space →L[ℂ] σ.Space).holderL
    R.maximalCompactHaar ⊤ 2 2).comp (ContinuousMap.toLp ⊤ R.maximalCompactHaar ℂ)

variable {σ}

/-- The product `h f` is represented by `k ↦ h(k) f(k)`. -/
theorem coeFn_compactMul (h : C(R.maximalCompact, ℂ)) (f : Lp σ.Space 2 R.maximalCompactHaar) :
    compactMul σ h f =ᵐ[R.maximalCompactHaar] fun k => h k • f k := by
  have h1 := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] σ.Space →L[ℂ] σ.Space).coeFn_holder
    (r := 2) (ContinuousMap.toLp ⊤ R.maximalCompactHaar ℂ h) f
  have h2 := ContinuousMap.coeFn_toLp (p := ⊤) (μ := R.maximalCompactHaar) (𝕜 := ℂ) h
  filter_upwards [h1, h2] with k hk1 hk2
  change ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] σ.Space →L[ℂ] σ.Space).holder 2
    (ContinuousMap.toLp ⊤ R.maximalCompactHaar ℂ h) f) k = _
  rw [hk1, ContinuousLinearMap.lsmul_apply, hk2]

/-- On classes of continuous functions the product is the pointwise product. -/
theorem compactMul_toLp (h : C(R.maximalCompact, ℂ)) (ψ : C(R.maximalCompact, σ.Space)) :
    compactMul σ h (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ) =
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (h • ψ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compactMul h (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ),
    ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) ψ,
    ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) (h • ψ)]
    with k h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.smul_apply']

/-- Multiplication by `h₁` after `h₂` is multiplication by `h₁ h₂`. -/
theorem compactMul_compactMul (h₁ h₂ : C(R.maximalCompact, ℂ))
    (f : Lp σ.Space 2 R.maximalCompactHaar) :
    compactMul σ h₁ (compactMul σ h₂ f) = compactMul σ (h₁ * h₂) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compactMul h₁ (compactMul σ h₂ f), coeFn_compactMul h₂ f,
    coeFn_compactMul (h₁ * h₂) f] with k e1 e2 e3
  rw [e1, e2, e3, smul_smul, ContinuousMap.mul_apply]

/-- Multiplication by the constant `1` is the identity. -/
theorem compactMul_one (f : Lp σ.Space 2 R.maximalCompactHaar) : compactMul σ 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compactMul 1 f] with k e1
  rw [e1, ContinuousMap.one_apply, one_smul]

variable (P) in
/-- A function on `K` is right invariant under `K ∩ M`: `h(k m) = h(k)` for `m ∈ K ∩ M`. -/
def IsCompactInvariant (h : R.maximalCompact → ℂ) : Prop :=
  ∀ (k m : R.maximalCompact), (m : G) ∈ P.zeroLeviSubgroup → h (k * m) = h k

variable (P) in
/-- The continuous functions on `K` that are right invariant under `K ∩ M`. -/
def compactInvariant : Submodule ℂ C(R.maximalCompact, ℂ) where
  carrier := {h | P.IsCompactInvariant h}
  add_mem' {a b} ha hb k m hm := by
    simp only [ContinuousMap.add_apply]
    rw [ha k m hm, hb k m hm]
  zero_mem' _ _ _ := rfl
  smul_mem' c h hh k m hm := by
    simp only [ContinuousMap.smul_apply]
    rw [hh k m hm]

theorem mem_compactInvariant {h : C(R.maximalCompact, ℂ)} :
    h ∈ P.compactInvariant ↔ P.IsCompactInvariant h :=
  Iff.rfl

/-- The product of a right `K ∩ M`-invariant function with a covariant function is
covariant. -/
theorem isCompactCovariant_smul {h : C(R.maximalCompact, ℂ)} (hh : P.IsCompactInvariant h)
    {ψ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ) :
    P.IsCompactCovariant σ ⇑(h • ψ) := by
  intro k m hk hm
  simp only [ContinuousMap.smul_apply']
  rw [hh k ⟨m, hk⟩ hm, hψ k m hk hm, map_smul]

/-- Multiplication by a right `K ∩ M`-invariant function preserves the compact picture. -/
theorem compactMul_mem_normalizedInductionCompact {h : C(R.maximalCompact, ℂ)}
    (hh : P.IsCompactInvariant h) {f : Lp σ.Space 2 R.maximalCompactHaar}
    (hf : f ∈ P.normalizedInductionCompact σ) :
    compactMul σ h f ∈ P.normalizedInductionCompact σ := by
  rw [mem_normalizedInductionCompact_iff] at hf ⊢
  intro k hk
  have hmp := (R.measurePreserving_mul_right_maximalCompactHaar k).quasiMeasurePreserving
  have h1 := hmp.ae_eq_comp (coeFn_compactMul h f)
  filter_upwards [h1, hf k hk, coeFn_compactMul h f] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx1
  rw [hx1, hx3, hx2, hh x k hk, map_smul]

variable (σ) in
/-- **Multiplication operators between principal series**: multiplication by a right
`K ∩ M`-invariant continuous function on `K`, as a bounded operator from the space of the
normalized induced representation with exponent `ν'` to the one with exponent `ν` (both are the
compact picture `normalizedInductionCompact P σ`), linear in the function. -/
def inductionMul (ν ν' : P.ComplexDual) :
    P.compactInvariant →ₗ[ℂ]
      (P.normalizedInductionSpace σ ν' →L[ℂ] P.normalizedInductionSpace σ ν) where
  toFun h := ((compactMul σ (h : C(R.maximalCompact, ℂ))).comp
      (P.normalizedInductionSpace σ ν').subtypeL).codRestrict _ fun F => by
    rw [P.normalizedInductionSpace_eq_compact σ ν]
    exact compactMul_mem_normalizedInductionCompact h.2
      (P.normalizedInductionSpace_le_compact σ ν' F.2)
  map_add' h₁ h₂ := by
    ext F : 2
    simp only [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_add, map_add, add_apply]
  map_smul' c h := by
    ext F : 2
    simp only [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, SetLike.val_smul, map_smul, smul_apply,
      RingHom.id_apply]

theorem coe_inductionMul_apply (ν ν' : P.ComplexDual) (h : P.compactInvariant)
    (F : P.normalizedInductionSpace σ ν') :
    (inductionMul σ ν ν' h F : Lp σ.Space 2 R.maximalCompactHaar) =
      compactMul σ (h : C(R.maximalCompact, ℂ)) F :=
  rfl

/-- On continuous vectors the multiplication operator is the pointwise product. -/
theorem inductionMul_compactPictureVector (ν ν' : P.ComplexDual) (h : P.compactInvariant)
    {ψ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ) :
    inductionMul σ ν ν' h (P.compactPictureVector ν' hψ) =
      P.compactPictureVector ν (isCompactCovariant_smul h.2 hψ) :=
  Subtype.ext (compactMul_toLp _ ψ)

/-! ### Density of the continuous vectors -/

/-- The restriction to `K` of a smooth vector is covariant. -/
theorem isCompactCovariant_normalizedInductionCompactRestriction {ν : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ ν) :
    P.IsCompactCovariant σ (P.normalizedInductionCompactRestriction σ ν F) :=
  fun k m _ hm => apply_mul_of_mem_normalizedInductionSmooth F.2 (k : G) m hm

/-- A smooth vector is the continuous vector of its restriction to `K`. -/
theorem normalizedInductionEmbed_eq_compactPictureVector {ν : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionEmbed σ ν F =
      P.compactPictureVector ν (isCompactCovariant_normalizedInductionCompactRestriction F) :=
  rfl

/-- Two continuous maps on the space of the induced representation that agree on the continuous
vectors are equal. -/
theorem ext_compactPictureVector {ν : P.ComplexDual} {Z : Type*} [TopologicalSpace Z]
    [T2Space Z] {A B : P.normalizedInductionSpace σ ν → Z} (hA : Continuous A)
    (hB : Continuous B)
    (h : ∀ (ψ : C(R.maximalCompact, σ.Space)) (hψ : P.IsCompactCovariant σ ψ),
      A (P.compactPictureVector ν hψ) = B (P.compactPictureVector ν hψ)) :
    A = B :=
  (P.denseRange_normalizedInductionEmbed σ ν).equalizer hA hB
    (funext fun F => h _ (isCompactCovariant_normalizedInductionCompactRestriction F))

/-! ### Intertwining with `K` -/

/-- The left translate `k ↦ h(k₀⁻¹ k)` of a function on `K`. -/
def compactLeftTranslate (k₀ : R.maximalCompact) (h : C(R.maximalCompact, ℂ)) :
    C(R.maximalCompact, ℂ) :=
  h.comp ⟨fun k => k₀⁻¹ * k, continuous_const.mul continuous_id⟩

theorem compactLeftTranslate_apply (k₀ : R.maximalCompact) (h : C(R.maximalCompact, ℂ))
    (k : R.maximalCompact) : compactLeftTranslate k₀ h k = h (k₀⁻¹ * k) :=
  rfl

theorem compactLeftTranslate_mem_compactInvariant (k₀ : R.maximalCompact)
    {h : C(R.maximalCompact, ℂ)} (hh : h ∈ P.compactInvariant) :
    compactLeftTranslate k₀ h ∈ P.compactInvariant := by
  intro k m hm
  simp only [compactLeftTranslate_apply]
  rw [← mul_assoc, hh _ m hm]

/-- **`K` intertwines the multiplication operators with translation of the multiplier**:
`π_ν(k₀) (h F) = (h(k₀⁻¹ ·)) (π_ν'(k₀) F)`. -/
theorem normalizedInductionRep_compact_inductionMul (ν ν' : P.ComplexDual)
    (k₀ : R.maximalCompact) (h : P.compactInvariant) (F : P.normalizedInductionSpace σ ν') :
    P.normalizedInductionRep σ ν (k₀ : G) (inductionMul σ ν ν' h F) =
      inductionMul σ ν ν'
          ⟨compactLeftTranslate k₀ h, compactLeftTranslate_mem_compactInvariant k₀ h.2⟩
        (P.normalizedInductionRep σ ν' (k₀ : G) F) := by
  set h' : P.compactInvariant :=
    ⟨compactLeftTranslate k₀ h, compactLeftTranslate_mem_compactInvariant k₀ h.2⟩ with hh'
  have hpt : ∀ (ψ : C(R.maximalCompact, σ.Space)) (hψ : P.IsCompactCovariant σ ψ),
      P.normalizedInductionRep σ ν (k₀ : G) (inductionMul σ ν ν' h (P.compactPictureVector ν' hψ)) =
        inductionMul σ ν ν' h' (P.normalizedInductionRep σ ν' (k₀ : G)
          (P.compactPictureVector ν' hψ)) := by
    intro ψ hψ
    have e1 := inductionMul_compactPictureVector ν ν' h hψ
    have e2 := normalizedInductionRep_compactPictureVector (ν := ν) (k₀ : G)
      (isCompactCovariant_smul h.2 hψ)
    have e3 := normalizedInductionRep_compactPictureVector (ν := ν') (k₀ : G) hψ
    have e4 := inductionMul_compactPictureVector ν ν' h'
      (isCompactCovariant_compactTranslate (ν := ν') (k₀ : G) hψ)
    calc _ = P.normalizedInductionRep σ ν (k₀ : G)
          (P.compactPictureVector ν (isCompactCovariant_smul h.2 hψ)) := congrArg _ e1
      _ = _ := e2
      _ = P.compactPictureVector ν (isCompactCovariant_smul h'.2
            (isCompactCovariant_compactTranslate (ν := ν') (k₀ : G) hψ)) := by
          refine compactPictureVector_congr ?_ _ _
          ext k
          simp only [ContinuousMap.smul_apply', compactTranslate_apply_compact, hh',
            compactLeftTranslate_apply]
      _ = _ := e4.symm
      _ = _ := congrArg _ e3.symm
  have key := ext_compactPictureVector
    ((P.normalizedInductionRep σ ν (k₀ : G)).continuous.comp (inductionMul σ ν ν' h).continuous)
    ((inductionMul σ ν ν' h').continuous.comp (P.normalizedInductionRep σ ν' (k₀ : G)).continuous)
    hpt
  exact congrFun key F

/-! ### Intertwining with `G` -/

/-- The right covariance `f(x s) = e^{μ(H(s))} f(x)` for `s ∈ Z_G(A) N`, where `H(s) ∈ 𝔞` is the
`𝔞`-coordinate of the `Z_G(A)`-component of `s`. -/
def IsRightCovariant (μ : P.ComplexDual) (f : G → ℂ) : Prop :=
  ∀ (x : G) (s : P.inducingSubgroup),
    f (x * s) = Complex.exp (μ (P.splitCoord (P.inducingLevi s))) * f x

theorem IsRightCovariant.translate {μ : P.ComplexDual} {f : G → ℂ} (hf : P.IsRightCovariant μ f)
    (g : G) : P.IsRightCovariant μ fun x => f (g⁻¹ * x) := by
  intro x s
  simp only
  rw [← mul_assoc, hf]

/-- The restriction to `K` of a continuous function on `G`. -/
def compactRestrict {f : G → ℂ} (hf : Continuous f) : C(R.maximalCompact, ℂ) :=
  ⟨fun k => f k, hf.comp continuous_subtype_val⟩

theorem compactRestrict_apply {f : G → ℂ} (hf : Continuous f) (k : R.maximalCompact) :
    compactRestrict hf k = f k :=
  rfl

theorem splitCoord_inducingLevi_of_mem {m : P.inducingSubgroup}
    (hm : (m : G) ∈ P.zeroLeviSubgroup) : P.splitCoord (P.inducingLevi m) = 0 := by
  have hL : P.inducingLevi m = ⟨m, hm.1⟩ :=
    Subtype.ext (P.inducingLevi_eq hm.1 P.nilradicalSubgroup.one_mem (mul_one _))
  rw [hL]
  exact P.splitCoord_of_mem hm

theorem compactRestrict_mem_compactInvariant {μ : P.ComplexDual} {f : G → ℂ}
    (hfc : Continuous f) (hf : P.IsRightCovariant μ f) :
    compactRestrict hfc ∈ P.compactInvariant := by
  intro k m hm
  have hmS : (m : G) ∈ P.inducingSubgroup := P.leviSubgroup_le_inducingSubgroup hm.1
  have h := hf (k : G) ⟨(m : G), hmS⟩
  have h0 : P.splitCoord (P.inducingLevi ⟨(m : G), hmS⟩) = 0 :=
    splitCoord_inducingLevi_of_mem (m := ⟨(m : G), hmS⟩) hm
  rw [h0, map_zero, Complex.exp_zero, one_mul] at h
  exact h

/-- `(σ ⊗ e^{ν + μ + ρ})(s) = e^{μ(H(s))} (σ ⊗ e^{ν + ρ})(s)`. -/
theorem inducingRep_add (ν μ : P.ComplexDual) (s : P.inducingSubgroup) :
    P.inducingRep σ (ν + μ) s =
      Complex.exp (μ (P.splitCoord (P.inducingLevi s))) • P.inducingRep σ ν s := by
  have hadd : (ν + μ) (P.splitCoord (P.inducingLevi s)) =
      ν (P.splitCoord (P.inducingLevi s)) + μ (P.splitCoord (P.inducingLevi s)) := rfl
  rw [inducingRep_apply, inducingRep_apply, smul_smul, ← Complex.exp_add, hadd]
  congr 2
  ring

/-- **Extension of a product**: if `f(x s) = e^{μ(H(s))} f(x)`, the extension with exponent `ν`
of `k ↦ f(k) ψ(k)` is `f` times the extension of `ψ` with exponent `ν + μ`. -/
theorem compactExtension_smul {ν μ : P.ComplexDual} {f : G → ℂ} (hf : P.IsRightCovariant μ f)
    (ψ : R.maximalCompact → σ.Space) (x : G) :
    P.compactExtension σ ν (fun k => f k • ψ k) x =
      f x • P.compactExtension σ (ν + μ) ψ x := by
  have hx : f x = Complex.exp (μ (P.splitCoord (P.inducingLevi (P.inducingPart x)))) *
      f (P.compactPart x) := by
    conv_lhs => rw [← P.compactPart_mul_inducingPart x]
    exact hf _ _
  simp only [compactExtension]
  rw [hx, map_smul, inducingRep_add, map_inv P.inducingLevi, P.splitCoord_inv, map_neg,
    Complex.exp_neg, smul_apply, smul_smul, mul_assoc, mul_comm (f _),
    ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- **`G` intertwines the multiplication operators with translation of the multiplier**: for
continuous `f` on `G` with `f(x s) = e^{μ(H(s))} f(x)`, if `h₁ = f|_K` and `h₂ = f(g⁻¹ ·)|_K`, then
`π_ν(g) (h₁ F) = h₂ (π_{ν+μ}(g) F)`. -/
theorem normalizedInductionRep_inductionMul (ν μ : P.ComplexDual) {f : G → ℂ}
    (hf : P.IsRightCovariant μ f) (g : G) (h₁ h₂ : P.compactInvariant)
    (hh₁ : ∀ k : R.maximalCompact, (h₁ : C(R.maximalCompact, ℂ)) k = f k)
    (hh₂ : ∀ k : R.maximalCompact, (h₂ : C(R.maximalCompact, ℂ)) k = f (g⁻¹ * k))
    (F : P.normalizedInductionSpace σ (ν + μ)) :
    P.normalizedInductionRep σ ν g (inductionMul σ ν (ν + μ) h₁ F) =
      inductionMul σ ν (ν + μ) h₂ (P.normalizedInductionRep σ (ν + μ) g F) := by
  have hpt : ∀ (ψ : C(R.maximalCompact, σ.Space)) (hψ : P.IsCompactCovariant σ ψ),
      P.normalizedInductionRep σ ν g (inductionMul σ ν (ν + μ) h₁
          (P.compactPictureVector (ν + μ) hψ)) =
        inductionMul σ ν (ν + μ) h₂ (P.normalizedInductionRep σ (ν + μ) g
          (P.compactPictureVector (ν + μ) hψ)) := by
    intro ψ hψ
    have e1 := inductionMul_compactPictureVector ν (ν + μ) h₁ hψ
    have e2 := normalizedInductionRep_compactPictureVector (ν := ν) g
      (isCompactCovariant_smul h₁.2 hψ)
    have e3 := normalizedInductionRep_compactPictureVector (ν := ν + μ) g hψ
    have e4 := inductionMul_compactPictureVector ν (ν + μ) h₂
      (isCompactCovariant_compactTranslate (ν := ν + μ) g hψ)
    calc _ = P.normalizedInductionRep σ ν g
          (P.compactPictureVector ν (isCompactCovariant_smul h₁.2 hψ)) := congrArg _ e1
      _ = _ := e2
      _ = P.compactPictureVector ν (isCompactCovariant_smul h₂.2
            (isCompactCovariant_compactTranslate (ν := ν + μ) g hψ)) := by
          refine compactPictureVector_congr ?_ _ _
          ext k
          have hfun : ⇑((h₁ : C(R.maximalCompact, ℂ)) • ψ) =
              fun k : R.maximalCompact => f k • ψ k := by
            funext k
            rw [ContinuousMap.smul_apply', hh₁]
          rw [ContinuousMap.smul_apply', compactTranslate_apply, compactTranslate_apply, hfun,
            compactExtension_smul hf, hh₂]
      _ = _ := e4.symm
      _ = _ := congrArg _ e3.symm
  have key := ext_compactPictureVector
    ((P.normalizedInductionRep σ ν g).continuous.comp (inductionMul σ ν (ν + μ) h₁).continuous)
    ((inductionMul σ ν (ν + μ) h₂).continuous.comp
      (P.normalizedInductionRep σ (ν + μ) g).continuous)
    hpt
  exact congrFun key F

end ParabolicPair

end Langlands.RealReductive
