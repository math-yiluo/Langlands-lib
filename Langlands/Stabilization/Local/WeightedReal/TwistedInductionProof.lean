import Langlands.Stabilization.Local.WeightedReal.TwistedInduction

/-! # The twisted operator in the compact picture -/

noncomputable section

open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open Langlands.RealReductive.ParabolicPair MeasureTheory

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace CompatibleInductionTwist

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {θ : G ≃ₜ* G} {ω : G →* ℂ} {U : σ.Space ≃ₗᵢ[ℂ] σ.Space}
  (h : CompatibleInductionTwist P σ ν θ ω U) (hω : UnitaryCharacter ω)

omit [IsTopologicalGroup G] in
private theorem nonzero (hω : UnitaryCharacter ω) (g : G) : ω g ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hω.2]; exact one_ne_zero)

private def onCompact : R.maximalCompact ≃ₜ* R.maximalCompact where
  toFun k := ⟨θ k, (h.compact k).mpr k.2⟩
  invFun k := ⟨θ.symm k, (h.compact _).mp (by rw [θ.apply_symm_apply]; exact k.2)⟩
  left_inv k := Subtype.ext (θ.symm_apply_apply k)
  right_inv k := Subtype.ext (θ.apply_symm_apply k)
  map_mul' k l := Subtype.ext (map_mul θ (k : G) l)
  continuous_toFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (θ.symm.continuous.comp continuous_subtype_val).subtype_mk _

include h in
private theorem preservesHaar :
    MeasurePreserving h.onCompact R.maximalCompactHaar R.maximalCompactHaar := by
  let e := h.onCompact
  let μ := R.maximalCompactHaar
  have he : Measurable e := e.continuous.measurable
  have : (μ.map e).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure μ e.toMulEquiv.toMonoidHom e.continuous e.surjective
  have : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact ⟨e.continuous.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μ.map e) μ⟩

private def sections (P : ParabolicPair R) (σ : HilbertRepresentation P.zeroLeviSubgroup) :
    Submodule ℂ C(R.maximalCompact, σ.Space) where
  carrier := {f | P.IsCompactCovariant σ f}
  zero_mem' := by intro k m hk hm; exact (map_zero _).symm
  add_mem' := by
    intro f g hf hg k m hk hm
    simp only [ContinuousMap.add_apply, hf k m hk hm, hg k m hk hm, map_add]
  smul_mem' := by
    intro c f hf k m hk hm
    simp only [ContinuousMap.smul_apply, hf k m hk hm, map_smul]

private def embed (P : ParabolicPair R) (σ : HilbertRepresentation P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : sections P σ →ₗ[ℂ] P.normalizedInductionSpace σ ν where
  toFun f := P.compactPictureVector (ψ := f.val) ν f.property
  map_add' f g := Subtype.ext (map_add (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ) c f.val)

private theorem dense (P : ParabolicPair R) (σ : HilbertRepresentation P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : DenseRange (embed P σ ν) := by
  refine (P.denseRange_normalizedInductionEmbed σ ν).mono ?_
  rintro _ ⟨F, rfl⟩
  refine ⟨⟨P.normalizedInductionCompactRestriction σ ν F, ?_⟩, rfl⟩
  intro k m _ hm
  exact apply_mul_of_mem_normalizedInductionSmooth F.2 k m hm

include h hω in
private theorem transform_exists (f : sections P σ) :
    ∃ f' : sections P σ, ∀ g : G, P.compactExtension σ ν f'.val (θ g) =
      (ω g)⁻¹ • U (P.compactExtension σ ν f.val g) := by
  have hf : P.IsCompactCovariant σ f.val := f.property
  let F := P.compactExtension σ ν f.val
  let T := fun g : G => (ω (θ.symm g))⁻¹ • U (F (θ.symm g))
  have hT (g : G) : T (θ g) = (ω g)⁻¹ • U (F g) := by simp only [T, θ.symm_apply_apply]
  have hc : Continuous T :=
    ((hω.1.comp θ.symm.continuous).inv₀ (fun x => nonzero hω _)).smul
      (U.continuous.comp ((continuous_compactExtension hf f.val.continuous).comp θ.symm.continuous))
  have hcov (g : G) (t : P.inducingSubgroup) : T (g * t) = P.inducingRep σ ν t⁻¹ (T g) := by
    obtain ⟨x, rfl⟩ := θ.surjective g
    let s : P.inducingSubgroup := ⟨θ.symm t, (h.parabolic _).mp
      (by rw [θ.apply_symm_apply]; exact t.2)⟩
    have hs : θ s = (t : G) := θ.apply_symm_apply t
    have hi : θ (↑s⁻¹ : G) = (↑t⁻¹ : G) := by rw [Subgroup.coe_inv, map_inv, hs, Subgroup.coe_inv]
    have hx : θ x * t = θ (x * s) := by rw [map_mul, hs]
    rw [hx, hT, hT, map_smul, h.intertwines _ _ hi, Subgroup.coe_inv, map_inv,
      map_mul, mul_inv, smul_smul]
    exact congrArg (fun v => ((ω x)⁻¹ * (ω s)⁻¹) • U v) (compactExtension_mul hf x s)
  let f' : C(R.maximalCompact, σ.Space) := ⟨fun k => T k, hc.comp continuous_subtype_val⟩
  have hf' : P.IsCompactCovariant σ f' := by
    intro k m hk hm
    let s : P.inducingSubgroup := ⟨m, P.leviSubgroup_le_inducingSubgroup hm.1⟩
    have hs : P.inducingRep σ ν s⁻¹ = σ.action ⟨m, hm⟩⁻¹ :=
      P.inducingRep_of_mem σ ν (m := s⁻¹) (P.zeroLeviSubgroup.inv_mem hm)
    rw [← hs]
    exact hcov k s
  refine ⟨⟨f', hf'⟩, fun g => Eq.trans ?_ (hT g)⟩
  change P.compactExtension σ ν f' (θ g) = T (θ g)
  obtain ⟨k, s, hs⟩ := P.exists_compact_mul_inducing (θ g)
  rw [compactExtension_eq hf' hs, ← hs, hcov]
  rfl

private def transform (f : sections P σ) : sections P σ := (h.transform_exists hω f).choose

include h hω in
private theorem transform_ext (f : sections P σ) (g : G) :
    P.compactExtension σ ν (h.transform hω f).val (θ g) =
      (ω g)⁻¹ • U (P.compactExtension σ ν f.val g) := (h.transform_exists hω f).choose_spec g

include h hω in
private theorem transform_apply (f : sections P σ) (k : R.maximalCompact) :
    (h.transform hω f).val (h.onCompact k) = (ω k)⁻¹ • U (f.val k) := by
  have hf : P.IsCompactCovariant σ f.val := f.property
  have ht : P.IsCompactCovariant σ (h.transform hω f).val := (h.transform hω f).property
  rw [← compactExtension_apply_compact (ν := ν) ht, ← compactExtension_apply_compact (ν := ν) hf]
  exact h.transform_ext hω f k

private def transformLinear : sections P σ →ₗ[ℂ] sections P σ where
  toFun := h.transform hω
  map_add' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro k
    obtain ⟨l, rfl⟩ := h.onCompact.surjective k
    change (h.transform hω (f + g)).val _ = ((h.transform hω f).val + (h.transform hω g).val) _
    rw [ContinuousMap.add_apply, h.transform_apply hω, h.transform_apply hω, h.transform_apply hω]
    change (ω l)⁻¹ • U (f.val l + g.val l) = _
    rw [map_add, smul_add]
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro k
    obtain ⟨l, rfl⟩ := h.onCompact.surjective k
    change (h.transform hω (c • f)).val _ = (c • (h.transform hω f).val) _
    rw [ContinuousMap.smul_apply, h.transform_apply hω, h.transform_apply hω]
    change (ω l)⁻¹ • U (c • f.val l) = _
    rw [map_smul, smul_comm]

include h hω in
private theorem norm_transform (f : sections P σ) :
    ‖embed P σ ν (h.transform hω f)‖ = ‖embed P σ ν f‖ := by
  let a := (embed P σ ν (h.transform hω f)).val
  let b := (embed P σ ν f).val
  let c := Lp.compMeasurePreserving _ h.preservesHaar a
  have hc : ∀ᵐ k ∂R.maximalCompactHaar, ‖c k‖ = ‖b k‖ := by
    have ha : ⇑a =ᵐ[R.maximalCompactHaar] (h.transform hω f).val :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) _
    have hb : ⇑b =ᵐ[R.maximalCompactHaar] f.val :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) _
    filter_upwards [Lp.coeFn_compMeasurePreserving a h.preservesHaar,
      h.preservesHaar.quasiMeasurePreserving.ae_eq_comp ha, hb] with k hk hk' hk''
    rw [show c k = (a ∘ h.onCompact) k from hk, hk', Function.comp_apply, hk'',
      h.transform_apply hω, norm_smul, norm_inv, hω.2, inv_one, one_mul, U.norm_map]
  change ‖a‖ = ‖b‖
  rw [← Lp.norm_compMeasurePreserving a h.preservesHaar]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hc.mono fun _ h' => h'.le))
    (Lp.norm_le_norm_of_ae_le (hc.mono fun _ h' => h'.ge))

include h hω in
private theorem transform_surjective : Function.Surjective (h.transform hω) := by
  let χ : G →* ℂ :=
    { toFun := fun x => (ω (θ.symm x))⁻¹
      map_one' := by rw [map_one, map_one, inv_one]
      map_mul' := fun x y => by rw [map_mul, map_mul, mul_inv] }
  have hu : UnitaryCharacter χ := by
    refine ⟨(hω.1.comp θ.symm.continuous).inv₀ (fun x => nonzero hω _), fun g => ?_⟩
    change ‖(ω (θ.symm g))⁻¹‖ = 1
    rw [norm_inv, hω.2, inv_one]
  have hi : CompatibleInductionTwist P σ ν θ.symm χ U.symm := by
    constructor
    · intro g
      simpa only [θ.apply_symm_apply] using (h.compact (θ.symm g)).symm
    · intro g
      simpa only [θ.apply_symm_apply] using (h.parabolic (θ.symm g)).symm
    · intro s t hst x
      have hts : θ t = (s : G) := by rw [← hst, θ.apply_symm_apply]
      apply U.injective
      change U _ = U ((ω (θ.symm s))⁻¹ • U.symm (P.inducingRep σ ν s x))
      rw [hst, map_smul, U.apply_symm_apply]
      have hx := h.intertwines t s hts (U.symm x)
      rw [U.apply_symm_apply] at hx
      rw [hx, inv_smul_smul₀ (nonzero hω _)]
  intro f
  refine ⟨hi.transform hu f, ?_⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  intro k
  obtain ⟨l, rfl⟩ := h.onCompact.surjective k
  have hk : hi.onCompact (h.onCompact l) = l := Subtype.ext (θ.symm_apply_apply l)
  have he := hi.transform_apply hu f (h.onCompact l)
  rw [hk] at he
  rw [h.transform_apply hω, he, map_smul, U.apply_symm_apply]
  have hχ : χ (h.onCompact l) = (ω l)⁻¹ := by
    change (ω (θ.symm (θ l)))⁻¹ = _
    rw [θ.symm_apply_apply]
  rw [hχ, inv_inv, inv_smul_smul₀ (nonzero hω _)]

private def extension : P.normalizedInductionSpace σ ν →ₗᵢ[ℂ] P.normalizedInductionSpace σ ν :=
  ((embed P σ ν).comp (h.transformLinear hω)).extendOfIsometry (dense P σ ν) (h.norm_transform hω)

include h hω in
private theorem extension_embed (f : sections P σ) :
    h.extension hω (embed P σ ν f) = embed P σ ν (h.transform hω f) :=
  ((embed P σ ν).comp (h.transformLinear hω)).extendOfIsometry_eq (dense P σ ν)
    (h.norm_transform hω) f

include h hω in
private theorem extension_surjective : Function.Surjective (h.extension hω) := by
  intro x
  exact (dense P σ ν).induction_on (p := fun y => y ∈ Set.range (h.extension hω)) x
    (h.extension hω).isometry.isClosedEmbedding.isClosed_range fun f => by
      obtain ⟨a, rfl⟩ := h.transform_surjective hω f
      exact ⟨embed P σ ν a, h.extension_embed hω a⟩

private def translate (ν : P.ComplexDual) (g : G) (f : sections P σ) : sections P σ :=
  ⟨P.compactTranslate (ψ := f.val) ν g f.property,
    P.isCompactCovariant_compactTranslate (ψ := f.val) (ν := ν) g f.property⟩

private theorem action_embed (ν : P.ComplexDual) (g : G) (f : sections P σ) :
    (P.normalizedInductionRep σ ν g) (embed P σ ν f) = embed P σ ν (translate ν g f) :=
  P.normalizedInductionRep_compactPictureVector (ψ := f.val) g f.property

include h hω in
private theorem translate_transform (g : G) (f : sections P σ) :
    translate ν (θ g) (h.transform hω f) = ω g • h.transform hω (translate ν g f) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro k
  obtain ⟨l, rfl⟩ := h.onCompact.surjective k
  change P.compactExtension σ ν (h.transform hω f).val ((θ g)⁻¹ * θ l) =
    ω g • (h.transform hω (translate ν g f)).val (h.onCompact l)
  rw [← map_inv, ← map_mul, h.transform_ext hω, h.transform_apply hω, map_mul, map_inv,
    mul_inv, inv_inv, smul_smul]
  rfl

include h hω in
private theorem extension_intertwines (g : G) (x : P.normalizedInductionSpace σ ν) :
    P.normalizedInductionRep σ ν (θ g) (h.extension hω x) =
      ω g • h.extension hω (P.normalizedInductionRep σ ν g x) := by
  induction x using (dense P σ ν).induction_on with
  | hp => exact isClosed_eq ((P.normalizedInductionRep σ ν _).continuous.comp
        (h.extension hω).continuous) (((h.extension hω).continuous.comp
        (P.normalizedInductionRep σ ν g).continuous).const_smul (ω g))
  | ih f => rw [h.extension_embed hω, action_embed, action_embed, h.extension_embed hω,
      h.translate_transform hω, map_smul]

end CompatibleInductionTwist

private theorem action_of_intertwiner {G X : Type*} [Group G] [TopologicalSpace G]
    (B : TwistedSpace G X) (δ : X) (ω : G →* ℂ) (π : HilbertRepresentation G)
    (V : π.Space ≃ₗᵢ[ℂ] π.Space)
    (hV : ∀ g x, π.action (B.ad δ g) (V x) = ω g • V (π.action g x)) :
    ∃ a : TwistedAction B ω π, a.op δ = V.toContinuousLinearEquiv.toContinuousLinearMap := by
  let T := V.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : IsUnit T := by
    refine isUnit_iff_exists.mpr ⟨V.symm.toContinuousLinearEquiv.toContinuousLinearMap, ?_, ?_⟩
    · exact ContinuousLinearMap.ext V.apply_symm_apply
    · exact ContinuousLinearMap.ext V.symm_apply_apply
  let op := fun γ => π.action ((B.chart δ).symm γ) * T
  have hop (g : G) : op (B.left g δ) = π.action g * T := by
    unfold op
    rw [show (B.chart δ).symm (B.left g δ) = g from (B.chart δ).symm_apply_apply g]
  refine ⟨⟨op, fun γ => ((Group.isUnit _).map π.action).mul hu, ?_, ?_⟩, ?_⟩
  · intro g γ x
    obtain ⟨y, rfl⟩ := (B.left_bijective δ).surjective γ
    rw [← B.mul_left, hop, hop, map_mul]
    rfl
  · intro γ g x
    obtain ⟨y, rfl⟩ := (B.left_bijective δ).surjective γ
    have had : B.right δ g = B.left (B.ad δ g) δ := ((B.chart δ).apply_symm_apply _).symm
    rw [B.commute, had, ← B.mul_left, hop, hop, map_mul]
    change π.action y (π.action (B.ad δ g) (V x)) = ω g • π.action y (V (π.action g x))
    rw [hV, map_smul]
  · change op δ = T
    simpa only [B.one_left, map_one, one_mul] using hop 1

open CompatibleInductionTwist in
/-- The intertwiner on the inducing space defines the twisted normalized induced action. -/
theorem twistedInduction
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : TwistedInductionStatement.{u,v,w,z} 𝔸 G X := by
  intro R P σ ν B hB δ ω U hω h
  let V := LinearIsometryEquiv.ofSurjective (h.extension hω) (h.extension_surjective hω)
  obtain ⟨a, ha⟩ := action_of_intertwiner B δ ω (P.normalizedInduction σ ν) V
    (h.extension_intertwines hω)
  refine ⟨a, ?_, fun f hf => ?_⟩
  · rw [ha]
    exact V.isometry
  · let s : sections P σ := ⟨f, hf⟩
    let t := h.transform hω s
    refine ⟨t.val, t.property, ?_, h.transform_ext hω s⟩
    rw [ha]
    exact h.extension_embed hω s

end Langlands.Stabilization.Local.WeightedReal
