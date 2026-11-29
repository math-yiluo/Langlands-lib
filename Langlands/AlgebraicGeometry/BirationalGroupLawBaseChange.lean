import Langlands.AlgebraicGeometry.StrictBirationalGroupLaw
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Base change of birational group laws -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

section Generization

variable {Y Y' T T' : Scheme.{u}} {c : Y' ⟶ Y} {q' : Y' ⟶ T'} {q : Y ⟶ T} {g : T' ⟶ T}

/-- In a cartesian square, a generization of the image of a point `y'` inside the fibre of
`q` lifts to a generization of `y'` inside the fibre of `q'`. The proof uses the flat
morphism between the scheme-theoretic fibres. -/
theorem exists_generization_of_isPullback (hsq : IsPullback c q' q g) (y' : Y') {η : Y}
    (hη : q η = q (c y')) (hηy : η ⤳ c y') :
    ∃ η' : Y', c η' = η ∧ q' η' = q' y' ∧ η' ⤳ y' := by
  set t' := q' y' with ht'
  have hfib := isPullback_fiberToSpecResidueField_of_isPullback hsq t'
  let φ : q'.fiber t' ⟶ q.fiber (g t') :=
    pullback.map q' (T'.fromSpecResidueField t') q (T.fromSpecResidueField (g t')) c
      (Spec.map (g.residueFieldMap t')) g hsq.w.symm (by simp)
  have hflat0 : Flat (Spec.map (g.residueFieldMap t')) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let := (g.residueFieldMap t').hom.toAlgebra
    exact (inferInstance : Module.Flat (T.residueField (g t')) (T'.residueField t'))
  have hflat : Flat φ := MorphismProperty.of_isPullback hfib.flip hflat0
  have hφι : φ ≫ q.fiberι (g t') = q'.fiberι t' ≫ c := pullback.lift_fst _ _ _
  have hφι' : ∀ x, q.fiberι (g t') (φ x) = c (q'.fiberι t' x) := fun x => by
    have := congrArg (fun k : q'.fiber t' ⟶ Y => k x) hφι
    simpa only [Scheme.Hom.comp_apply] using this
  have hgt : g t' = q (c y') := by
    have := congrArg (fun k : Y' ⟶ T => k y') hsq.w
    simpa only [Scheme.Hom.comp_apply] using this.symm
  -- the point `η` in the fibre of `q` over `g t'`
  let ηf : q.fiber (g t') := (q.fiberHomeo (g t')).symm ⟨η, by
    change q η = g t'
    rw [hη, hgt]⟩
  have hηf : q.fiberι (g t') ηf = η := q.fiberι_fiberHomeo_symm _ _
  let yf : q'.fiber t' := q'.asFiber y'
  have hyf : q'.fiberι t' yf = y' := q'.fiberι_asFiber y'
  have hφyf : q.fiberι (g t') (φ yf) = c y' := by
    rw [hφι', hyf]
  have hspec : ηf ⤳ φ yf := by
    rw [← (q.fiberι (g t')).isEmbedding.isInducing.specializes_iff, hηf, hφyf]
    exact hηy
  obtain ⟨z, hz, hφz⟩ := Flat.generalizingMap φ hspec
  refine ⟨q'.fiberι t' z, ?_, ?_, ?_⟩
  · rw [← hφι', hφz, hηf]
  · have hz' : q'.fiberι t' z ∈ Set.range (q'.fiberι t') := ⟨z, rfl⟩
    rw [q'.range_fiberι t'] at hz'
    exact hz'
  · rw [← hyf]
    exact hz.map (q'.fiberι t').continuous

/-- Fibrewise density of generizations is preserved by base change. -/
theorem FibreGenerizationDense.of_isPullback (hsq : IsPullback c q' q g) {W : Set Y}
    (hW : FibreGenerizationDense q W) : FibreGenerizationDense q' (c ⁻¹' W) := by
  intro y'
  obtain ⟨η, hηW, hηq, hηy⟩ := hW (c y')
  obtain ⟨η', hη'c, hη'q, hη'y⟩ := exists_generization_of_isPullback hsq y' hηq hηy
  exact ⟨η', by simpa [hη'c] using hηW, hη'q, hη'y⟩

end Generization

/-- Fibrewise density of generizations passes to larger sets. -/
theorem FibreGenerizationDense.mono {X S : Scheme.{u}} {p : X ⟶ S} {U V : Set X}
    (hU : FibreGenerizationDense p U) (hUV : U ⊆ V) : FibreGenerizationDense p V := by
  intro x
  obtain ⟨y, hy, hpy, hyx⟩ := hU x
  exact ⟨y, hUV hy, hpy, hyx⟩

section Product

variable {S S' X X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X}

/-- The comparison `X' ×_{S'} X' ⟶ X ×_S X` of a cartesian square `X' = X ×_S S'`. -/
abbrev prodMap (h : IsPullback a f' f g) : pullback f' f' ⟶ pullback f f :=
  pullback.map f' f' f f a a g h.w.symm h.w.symm

/-- The first projection of `prodMap h`. -/
@[reassoc (attr := simp)]
theorem prodMap_fst (h : IsPullback a f' f g) :
    prodMap h ≫ pullback.fst f f = pullback.fst f' f' ≫ a :=
  pullback.lift_fst _ _ _

/-- The second projection of `prodMap h`. -/
@[reassoc (attr := simp)]
theorem prodMap_snd (h : IsPullback a f' f g) :
    prodMap h ≫ pullback.snd f f = pullback.snd f' f' ≫ a :=
  pullback.lift_snd _ _ _

/-- `X' ×_{S'} X'` is the base change of `X ×_S X` along the first projection. -/
theorem isPullback_prodMap_fst (h : IsPullback a f' f g) :
    IsPullback (prodMap h) (pullback.fst f' f') (pullback.fst f f) a := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    refine pullback.lift s.snd
      (h.lift (s.fst ≫ pullback.snd f f) (s.snd ≫ f') ?_) ?_
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.condition,
        Category.assoc, h.w, Category.assoc]
    · simp
  · intro s
    apply pullback.hom_ext
    · simp [s.condition]
    · simp
  · intro s
    simp
  · intro s m hfst hsnd
    apply pullback.hom_ext
    · simpa using hsnd
    · apply h.hom_ext
      · have := congrArg (· ≫ pullback.snd f f) hfst
        simpa using this
      · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, IsPullback.lift_snd,
          ← pullback.condition, ← Category.assoc, hsnd]

/-- `X' ×_{S'} X'` is the base change of `X ×_S X` along the second projection. -/
theorem isPullback_prodMap_snd (h : IsPullback a f' f g) :
    IsPullback (prodMap h) (pullback.snd f' f') (pullback.snd f f) a := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    refine pullback.lift
      (h.lift (s.fst ≫ pullback.fst f f) (s.snd ≫ f') ?_) s.snd ?_
    · rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition,
        Category.assoc, h.w, Category.assoc]
    · simp
  · intro s
    apply pullback.hom_ext
    · simp
    · simp [s.condition]
  · intro s
    simp
  · intro s m hfst hsnd
    apply pullback.hom_ext
    · apply h.hom_ext
      · have := congrArg (· ≫ pullback.fst f f) hfst
        simpa using this
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, IsPullback.lift_snd,
          pullback.condition, ← Category.assoc, hsnd]
    · simpa using hsnd

/-- `X' ×_{S'} X'` is the base change of `X ×_S X` along `S' ⟶ S`. -/
theorem isPullback_prodMap (h : IsPullback a f' f g) :
    IsPullback (prodMap h) (pullback.fst f' f' ≫ f') (pullback.fst f f ≫ f) g :=
  (isPullback_prodMap_fst h).paste_vert h

end Product

namespace BirationalGroupLaw

variable {S S' X X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X}

/-- The domain of the base-changed law: the preimage of the domain of `m`. -/
abbrev baseChangeDomain (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    (pullback f' f').Opens :=
  prodMap h ⁻¹ᵁ m.domain

/-- The base-changed law on its domain, as a lift into `X' = X ×_S S'`. -/
def baseChangeMul (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    (m.baseChangeDomain h).toScheme ⟶ X' :=
  h.lift ((prodMap h ∣_ m.domain) ≫ m.mul)
    ((m.baseChangeDomain h).ι ≫ pullback.fst f' f' ≫ f') (by
      rw [Category.assoc, m.mul_comp, morphismRestrict_ι_assoc, prodMap_fst_assoc,
        Category.assoc, Category.assoc, h.w])

/-- The base-changed law lies over the original law. -/
@[reassoc (attr := simp)]
theorem baseChangeMul_a (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    m.baseChangeMul h ≫ a = (prodMap h ∣_ m.domain) ≫ m.mul :=
  h.lift_fst _ _ _

/-- The base-changed law respects the structure morphisms to `S'`. -/
@[reassoc (attr := simp)]
theorem baseChangeMul_comp (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    m.baseChangeMul h ≫ f' = (m.baseChangeDomain h).ι ≫ pullback.fst f' f' ≫ f' :=
  h.lift_snd _ _ _

/-- The restriction of `prodMap h` to the domains is cartesian over the left translations. -/
theorem isPullback_leftTranslation (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    IsPullback (prodMap h ∣_ m.domain)
      (leftTranslation f' (m.baseChangeDomain h) (m.baseChangeMul h) (m.baseChangeMul_comp h))
      (leftTranslation f m.domain m.mul m.mul_comp) (prodMap h) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_prodMap h)
  · have hL' : leftTranslation f' (m.baseChangeDomain h) (m.baseChangeMul h)
        (m.baseChangeMul_comp h) ≫ pullback.fst f' f' ≫ f' =
          (m.baseChangeDomain h).ι ≫ pullback.fst f' f' ≫ f' := by
      simp [leftTranslation]
    have hL : leftTranslation f m.domain m.mul m.mul_comp ≫ pullback.fst f f ≫ f =
        m.domain.ι ≫ pullback.fst f f ≫ f := by
      simp [leftTranslation]
    rw [hL', hL]
    exact (isPullback_morphismRestrict (prodMap h) m.domain).paste_vert (isPullback_prodMap h)
  · apply pullback.hom_ext
    · simp [leftTranslation]
    · simp [leftTranslation]

/-- The restriction of `prodMap h` to the domains is cartesian over the right translations. -/
theorem isPullback_rightTranslation (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    IsPullback (prodMap h ∣_ m.domain)
      (rightTranslation f' (m.baseChangeDomain h) (m.baseChangeMul h) (m.baseChangeMul_comp h))
      (rightTranslation f m.domain m.mul m.mul_comp) (prodMap h) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_prodMap h)
  · have hR' : rightTranslation f' (m.baseChangeDomain h) (m.baseChangeMul h)
        (m.baseChangeMul_comp h) ≫ pullback.fst f' f' ≫ f' =
          (m.baseChangeDomain h).ι ≫ pullback.fst f' f' ≫ f' := by
      simp [rightTranslation]
    have hR : rightTranslation f m.domain m.mul m.mul_comp ≫ pullback.fst f f ≫ f =
        m.domain.ι ≫ pullback.fst f f ≫ f := by
      simp [rightTranslation, m.mul_comp]
    rw [hR', hR]
    exact (isPullback_morphismRestrict (prodMap h) m.domain).paste_vert (isPullback_prodMap h)
  · apply pullback.hom_ext
    · simp [rightTranslation]
    · simp [rightTranslation]

/-- The base change of a birational group law along a cartesian square `X' = X ×_S S'`. -/
def baseChange (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    BirationalGroupLaw f' where
  domain := m.baseChangeDomain h
  mul := m.baseChangeMul h
  mul_comp := m.baseChangeMul_comp h
  domain_dense := FibreGenerizationDense.of_isPullback (isPullback_prodMap h) m.domain_dense
  isOpenImmersion_leftTranslation := by
    have := m.isOpenImmersion_leftTranslation
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (m.isPullback_leftTranslation h) this
  leftTranslation_dense := by
    refine (FibreGenerizationDense.of_isPullback (isPullback_prodMap h)
      m.leftTranslation_dense).mono ?_
    rw [← Set.image_univ, ← Scheme.image_preimage_eq_of_isPullback
      (m.isPullback_leftTranslation h)]
    exact Set.image_subset_range _ _
  isOpenImmersion_rightTranslation := by
    have := m.isOpenImmersion_rightTranslation
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (m.isPullback_rightTranslation h) this
  rightTranslation_dense := by
    refine (FibreGenerizationDense.of_isPullback (isPullback_prodMap h)
      m.rightTranslation_dense).mono ?_
    rw [← Set.image_univ, ← Scheme.image_preimage_eq_of_isPullback
      (m.isPullback_rightTranslation h)]
    exact Set.image_subset_range _ _
  assoc := by
    intro T a₁ b₁ c₁ d₁ hac hba hbc hda hdc
    have hrf : ∀ (k : T ⟶ (m.baseChangeDomain h).toScheme),
        k ≫ (prodMap h ∣_ m.domain) ≫ m.domain.ι ≫ pullback.fst f f =
          k ≫ (m.baseChangeDomain h).ι ≫ pullback.fst f' f' ≫ a := fun k => by
      simp
    have hrs : ∀ (k : T ⟶ (m.baseChangeDomain h).toScheme),
        k ≫ (prodMap h ∣_ m.domain) ≫ m.domain.ι ≫ pullback.snd f f =
          k ≫ (m.baseChangeDomain h).ι ≫ pullback.snd f' f' ≫ a := fun k => by
      simp
    have key := m.assoc T (a₁ ≫ (prodMap h ∣_ m.domain)) (b₁ ≫ (prodMap h ∣_ m.domain))
      (c₁ ≫ (prodMap h ∣_ m.domain)) (d₁ ≫ (prodMap h ∣_ m.domain))
      (by simp only [Category.assoc, hrs, hrf]; rw [reassoc_of% hac])
      (by simp only [Category.assoc, hrf]; rw [reassoc_of% hba, baseChangeMul_a])
      (by simp only [Category.assoc, hrs]; rw [reassoc_of% hbc])
      (by simp only [Category.assoc, hrf]; rw [reassoc_of% hda])
      (by simp only [Category.assoc, hrs]; rw [reassoc_of% hdc, baseChangeMul_a])
    apply h.hom_ext
    · simp only [Category.assoc, baseChangeMul_a]
      simpa only [Category.assoc] using key
    · simp only [Category.assoc, baseChangeMul_comp]
      rw [reassoc_of% hba, reassoc_of% hda, baseChangeMul_comp]

/-- The domain of the base-changed law. -/
@[simp] theorem baseChange_domain (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    (m.baseChange h).domain = prodMap h ⁻¹ᵁ m.domain := rfl

/-- The multiplication of the base-changed law. -/
@[simp] theorem baseChange_mul (m : BirationalGroupLaw f) (h : IsPullback a f' f g) :
    (m.baseChange h).mul = m.baseChangeMul h := rfl

end BirationalGroupLaw

section Strict

variable {S S' X X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X}

/-- Square density relative to a projection is preserved by base change. -/
theorem SquareFibreGenerizationDense.of_isPullback (h : IsPullback a f' f g)
    {q : pullback f f ⟶ X} {q' : pullback f' f' ⟶ X'} (hq : IsPullback (prodMap h) q' q a)
    {X₀ : X.Opens} {W : Set ↑(pullback f f)} {W' : Set ↑(pullback f' f')}
    (hW : (prodMap h) ⁻¹' W ⊆ W') (hd : SquareFibreGenerizationDense f q X₀ W) :
    SquareFibreGenerizationDense f' q' (a ⁻¹ᵁ X₀) W' := by
  intro p' h1 h2
  have e1 : pullback.fst f f (prodMap h p') = a (pullback.fst f' f' p') := by
    rw [← Scheme.Hom.comp_apply, prodMap_fst, Scheme.Hom.comp_apply]
  have e2 : pullback.snd f f (prodMap h p') = a (pullback.snd f' f' p') := by
    rw [← Scheme.Hom.comp_apply, prodMap_snd, Scheme.Hom.comp_apply]
  obtain ⟨η, hηW, hηq, hηp⟩ := hd (prodMap h p') (by rw [e1]; exact h1) (by rw [e2]; exact h2)
  obtain ⟨η', hη'c, hη'q, hη'p⟩ := exists_generization_of_isPullback hq p' hηq hηp
  exact ⟨η', hW (by rw [Set.mem_preimage, hη'c]; exact hηW), hη'q, hη'p⟩

/-- The preimage of the image of the strict open under a translation is contained in the image
of its preimage. -/
theorem preimage_image_leftTranslation_subset (m : BirationalGroupLaw f) (h : IsPullback a f' f g)
    (U : (pullback f f).Opens) :
    prodMap h ⁻¹' ((leftTranslation f m.domain m.mul m.mul_comp) '' (m.domain.ι ⁻¹ᵁ U)) ⊆
      (leftTranslation f' (m.baseChange h).domain (m.baseChange h).mul
          (m.baseChange h).mul_comp) '' ((m.baseChange h).domain.ι ⁻¹ᵁ (prodMap h ⁻¹ᵁ U)) := by
  rw [← Scheme.image_preimage_eq_of_isPullback (m.isPullback_leftTranslation h)]
  refine Set.image_mono ?_
  intro x hx
  change (m.baseChangeDomain h).ι x ∈ prodMap h ⁻¹ᵁ U
  change m.domain.ι ((prodMap h ∣_ m.domain) x) ∈ U at hx
  rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at hx
  exact hx

/-- The analogue of `preimage_image_leftTranslation_subset` for right translations. -/
theorem preimage_image_rightTranslation_subset (m : BirationalGroupLaw f) (h : IsPullback a f' f g)
    (U : (pullback f f).Opens) :
    prodMap h ⁻¹' ((rightTranslation f m.domain m.mul m.mul_comp) '' (m.domain.ι ⁻¹ᵁ U)) ⊆
      (rightTranslation f' (m.baseChange h).domain (m.baseChange h).mul
          (m.baseChange h).mul_comp) '' ((m.baseChange h).domain.ι ⁻¹ᵁ (prodMap h ⁻¹ᵁ U)) := by
  rw [← Scheme.image_preimage_eq_of_isPullback (m.isPullback_rightTranslation h)]
  refine Set.image_mono ?_
  intro x hx
  change (m.baseChangeDomain h).ι x ∈ prodMap h ⁻¹ᵁ U
  change m.domain.ι ((prodMap h ∣_ m.domain) x) ∈ U at hx
  rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at hx
  exact hx

/-- If the law maps the part of its domain inside `U` into `X₀`, the base-changed law maps the
part of its domain inside the preimage of `U` into the preimage of `X₀`. -/
theorem baseChangeMul_preimage_le {m : BirationalGroupLaw f} {X₀ : X.Opens}
    (h : IsPullback a f' f g) {U : (pullback f f).Opens}
    (hUm : m.domain.ι ⁻¹ᵁ U ≤ m.mul ⁻¹ᵁ X₀) :
    (m.baseChangeDomain h).ι ⁻¹ᵁ (prodMap h ⁻¹ᵁ U) ≤ m.baseChangeMul h ⁻¹ᵁ (a ⁻¹ᵁ X₀) := by
  intro x hx
  change prodMap h ((m.baseChangeDomain h).ι x) ∈ U at hx
  change a (m.baseChangeMul h x) ∈ X₀
  have hx' : (prodMap h ∣_ m.domain) x ∈ m.domain.ι ⁻¹ᵁ U := by
    change m.domain.ι ((prodMap h ∣_ m.domain) x) ∈ U
    rwa [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have := hUm hx'
  change m.mul ((prodMap h ∣_ m.domain) x) ∈ X₀ at this
  rwa [← Scheme.Hom.comp_apply, BirationalGroupLaw.baseChangeMul_a, Scheme.Hom.comp_apply]

/-- Strictness on an open subscheme is preserved by base change. -/
theorem BirationalGroupLaw.IsStrictOn.baseChange {m : BirationalGroupLaw f} {X₀ : X.Opens}
    (hm : m.IsStrictOn X₀) (h : IsPullback a f' f g) :
    (m.baseChange h).IsStrictOn (a ⁻¹ᵁ X₀) := by
  obtain ⟨U, hUD, hUf, hUs, hUm, d1, d2, d3, d4, d5, d6⟩ := hm
  have hf := isPullback_prodMap_fst h
  have hs := isPullback_prodMap_snd h
  have hid : ∀ {W : Set ↑(pullback f f)}, prodMap h ⁻¹' W ⊆ prodMap h ⁻¹' W := fun hx => hx
  refine ⟨prodMap h ⁻¹ᵁ U, fun x hx => hUD hx, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    SquareFibreGenerizationDense.of_isPullback h hf hid d1,
    SquareFibreGenerizationDense.of_isPullback h hs hid d2,
    SquareFibreGenerizationDense.of_isPullback h hf
      (preimage_image_leftTranslation_subset m h U) d3,
    SquareFibreGenerizationDense.of_isPullback h hs
      (preimage_image_leftTranslation_subset m h U) d4,
    SquareFibreGenerizationDense.of_isPullback h hf
      (preimage_image_rightTranslation_subset m h U) d5,
    SquareFibreGenerizationDense.of_isPullback h hs
      (preimage_image_rightTranslation_subset m h U) d6⟩
  · have := hUf hx
    change pullback.fst f f (prodMap h x) ∈ X₀ at this
    change a (pullback.fst f' f' x) ∈ X₀
    rwa [← Scheme.Hom.comp_apply, prodMap_fst, Scheme.Hom.comp_apply] at this
  · have := hUs hx
    change pullback.snd f f (prodMap h x) ∈ X₀ at this
    change a (pullback.snd f' f' x) ∈ X₀
    rwa [← Scheme.Hom.comp_apply, prodMap_snd, Scheme.Hom.comp_apply] at this
  · exact baseChangeMul_preimage_le h hUm hx

end Strict

end Langlands.AlgebraicGeometry
