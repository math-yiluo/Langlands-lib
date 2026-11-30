import Langlands.AbelianScheme.TranslationExtension.SelfTranslation

/-! # The birational group law of a model with the translation extension property -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.TranslationExtension

open Langlands.AlgebraicGeometry

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {B : AbelianScheme (Spec (CommRingCat.of K))} {X : Over (Spec (CommRingCat.of R))}
  {e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj X}
  [Smooth X.hom] [IsSeparated X.hom]

/-- The self-translation data for the group law. -/
abbrev MulTranslation (e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj X) :=
  SelfTranslation e (fun x y => (x ≫ 𝟙 B.X) * y)

/-- The self-translation data for the inverse translations. -/
abbrev InvTranslation (e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj X) :=
  SelfTranslation e (fun x y => (x ≫ ι[B.X]) * y)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
lemma hop₁₂ {S : Over (Spec (CommRingCat.of K))} (x y : S ⟶ B.X) :
    (x ≫ ι[B.X]) * ((x ≫ 𝟙 B.X) * y) = y := by
  rw [Category.comp_id, ← Hom.inv_def, inv_mul_cancel_left]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
lemma hop₂₁ {S : Over (Spec (CommRingCat.of K))} (x y : S ⟶ B.X) :
    (x ≫ 𝟙 B.X) * ((x ≫ ι[B.X]) * y) = y := by
  rw [Category.comp_id, ← Hom.inv_def, mul_inv_cancel_left]

variable (L₁ : MulTranslation e) (L₂ : InvTranslation e)

/-- The symmetry `(x, y) ↦ (y, x)` of `X ×_R X`. -/
abbrev swap (X : Over (Spec (CommRingCat.of R))) : pullback X.hom X.hom ⟶ pullback X.hom X.hom :=
  (pullbackSymmetry X.hom X.hom).hom

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma swap_fst : swap X ≫ pullback.fst X.hom X.hom = pullback.snd X.hom X.hom :=
  pullbackSymmetry_hom_comp_fst _ _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma swap_snd : swap X ≫ pullback.snd X.hom X.hom = pullback.fst X.hom X.hom :=
  pullbackSymmetry_hom_comp_snd _ _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma swap_swap : swap X ≫ swap X = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
lemma swap_swap_apply (x : ↑(pullback X.hom X.hom)) : swap X (swap X x) = x := by
  have := congrArg (fun g => g.base x) (swap_swap (X := X))
  simpa only [Scheme.Hom.comp_base, TopCat.comp_app, Scheme.Hom.id_base, TopCat.id_app]
    using this

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth X.hom]
  [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma swap_pT : swap X ≫ pullback.fst X.hom X.hom ≫ X.hom = pullback.fst X.hom X.hom ≫ X.hom := by
  rw [swap_fst_assoc, ← pullback.condition]

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma isGood_swap {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) :
    IsGood (pullback.fst X.hom X.hom ≫ X.hom) (swap X x) :=
  isGood_map_of_flat (swap X) swap_pT hx

/-- The open subscheme of `X ×_R X` where the translation by the first coordinate is inverted by
the inverse translation. -/
def leftDomain : (pullback X.hom X.hom).Opens :=
  ((L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.V.ι).opensRange

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma leftDomain_le : leftDomain L₁ L₂ ≤ L₁.V := by
  rintro _ ⟨y, rfl⟩
  exact ((L₁.Φ ⁻¹ᵁ L₂.V).ι y).2

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma mem_leftDomain_of_isGood {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) : x ∈ leftDomain L₁ L₂ := by
  let y : L₁.V.toScheme := ⟨x, L₁.mem_V_of_isGood hx⟩
  have hy : L₁.Φ y ∈ L₂.V := L₂.mem_V_of_isGood (L₁.isGood_Φ hx)
  exact ⟨⟨y, hy⟩, rfl⟩

/-- The domain of the birational group law. -/
def domain : (pullback X.hom X.hom).Opens :=
  leftDomain L₁ L₂ ⊓ swap X ⁻¹ᵁ leftDomain L₁ L₂

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma mem_domain_of_isGood {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) : x ∈ domain L₁ L₂ :=
  ⟨mem_leftDomain_of_isGood L₁ L₂ hx, mem_leftDomain_of_isGood L₁ L₂ (isGood_swap hx)⟩

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma domain_le : domain L₁ L₂ ≤ L₁.V :=
  inf_le_left.trans (leftDomain_le L₁ L₂)

/-- The law on the domain. -/
def mul : (domain L₁ L₂).toScheme ⟶ X.left :=
  (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) ≫ L₁.t.1

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma mul_comp :
    mul L₁ L₂ ≫ X.hom = (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom ≫ X.hom := by
  rw [mul, Category.assoc, L₁.t.2, Scheme.homOfLE_ι_assoc]

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma ι_homOfLE_apply (d : (domain L₁ L₂).toScheme) :
    L₁.V.ι ((pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) d) = (domain L₁ L₂).ι d := by
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma leftTranslation_eq :
    leftTranslation X.hom (domain L₁ L₂) (mul L₁ L₂) (mul_comp L₁ L₂) =
      (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) ≫ L₁.Φ := by
  apply pullback.hom_ext
  · simp [leftTranslation]
  · simp [leftTranslation, mul]

lemma isOpenImmersion_Φ_restrict : IsOpenImmersion ((L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.Φ) :=
  (isOpenImmersion_of_restrict_inverse L₁.Φ L₂.Φ
    (SelfTranslation.restrict_comp_eq e L₁ L₂ fun x y => hop₁₂ x y)
    (SelfTranslation.restrict_comp_eq e L₂ L₁ fun x y => hop₂₁ x y)).1

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma range_homOfLE_subset :
    Set.range ((pullback X.hom X.hom).homOfLE (domain_le L₁ L₂)).base ⊆
      Set.range (L₁.Φ ⁻¹ᵁ L₂.V).ι.base := by
  rintro _ ⟨d, rfl⟩
  obtain ⟨o, ho⟩ := d.2.1
  refine ⟨o, L₁.V.ι.isOpenEmbedding.injective ?_⟩
  rw [ι_homOfLE_apply, ← Scheme.Hom.comp_apply]
  exact ho

theorem isOpenImmersion_leftTranslation :
    IsOpenImmersion (leftTranslation X.hom (domain L₁ L₂) (mul L₁ L₂) (mul_comp L₁ L₂)) := by
  rw [leftTranslation_eq]
  let g₀ := IsOpenImmersion.lift (L₁.Φ ⁻¹ᵁ L₂.V).ι _ (range_homOfLE_subset L₁ L₂)
  have hg₀ : g₀ ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι = (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion g₀ := by
    have : IsOpenImmersion (g₀ ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι) := by rw [hg₀]; infer_instance
    exact IsOpenImmersion.of_comp g₀ (L₁.Φ ⁻¹ᵁ L₂.V).ι
  have := isOpenImmersion_Φ_restrict L₁ L₂
  rw [← hg₀, Category.assoc]
  infer_instance

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
/-- On the generic fibre the law is the group law of `B`. -/
lemma mul_gen {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K))
    (q : S ⟶ (domain L₁ L₂).toScheme)
    (hq : q ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom ≫ X.hom =
      k ≫ specGenericFibreInclusion R K) :
    bpt e k (q ≫ mul L₁ L₂) (by rw [Category.assoc, mul_comp, hq]) =
      bpt e k (q ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom)
          (by simpa only [Category.assoc] using hq) *
        bpt e k (q ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
          (by
            simp only [Category.assoc]
            rw [← pullback.condition]
            simpa only [Category.assoc] using hq) := by
  have h := L₁.gen_of_eq k (q ≫ (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂))
    (q ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom)
    (q ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom) (q ≫ mul L₁ L₂)
    (by simp only [Category.assoc, Scheme.homOfLE_ι_assoc])
    (by simp only [Category.assoc, Scheme.homOfLE_ι_assoc])
    (by simp only [mul, Category.assoc])
    (by simpa only [Category.assoc] using hq)
    (by
      simp only [Category.assoc]
      rw [← pullback.condition]
      simpa only [Category.assoc] using hq)
    (by rw [Category.assoc, mul_comp, hq])
  rw [h, Category.comp_id]

/-- The point of the domain of the first translation lying over the swap of a point of the
domain. -/
def swapLift : (domain L₁ L₂).toScheme ⟶ L₁.V.toScheme :=
  IsOpenImmersion.lift L₁.V.ι ((domain L₁ L₂).ι ≫ swap X) (by
    rintro _ ⟨d, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact leftDomain_le L₁ L₂ d.2.2)

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma swapLift_ι : swapLift L₁ L₂ ≫ L₁.V.ι = (domain L₁ L₂).ι ≫ swap X :=
  IsOpenImmersion.lift_fac _ _ _

/-- Commutativity: the law at `(x, y)` equals the law at `(y, x)`. -/
lemma homOfLE_t_eq_swapLift_t :
    (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) ≫ L₁.t.1 = swapLift L₁ L₂ ≫ L₁.t.1 := by
  apply ext_of_generic R K (t := (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom ≫ X.hom)
    (f := X.hom)
  · rw [Category.assoc, L₁.t.2, Scheme.homOfLE_ι_assoc]
  · rw [Category.assoc, L₁.t.2, swapLift_ι_assoc, swap_pT]
  intro S k p hp
  have hxK : (p ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by simpa only [Category.assoc] using hp
  have hyK : (p ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc]; rw [← pullback.condition]; simpa only [Category.assoc] using hp
  have hLK : (p ≫ (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) ≫ L₁.t.1) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc]; rw [L₁.t.2, Scheme.homOfLE_ι_assoc]
    simpa only [Category.assoc] using hp
  have hRK : (p ≫ swapLift L₁ L₂ ≫ L₁.t.1) ≫ X.hom = k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc]; rw [L₁.t.2, swapLift_ι_assoc, swap_pT]
    simpa only [Category.assoc] using hp
  have e1 := L₁.gen_of_eq k (p ≫ (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂)) _ _ _
    (by simp only [Category.assoc, Scheme.homOfLE_ι_assoc])
    (by simp only [Category.assoc, Scheme.homOfLE_ι_assoc]) (Category.assoc _ _ _)
    hxK hyK hLK
  have e2 := L₁.gen_of_eq k (p ≫ swapLift L₁ L₂) _ _ _
    (by simp only [Category.assoc, swapLift_ι_assoc, swap_fst])
    (by simp only [Category.assoc, swapLift_ι_assoc, swap_snd]) (Category.assoc _ _ _)
    hyK hxK hRK
  refine eq_of_bpt_eq e k hLK hRK ?_
  rw [e1, e2, Category.comp_id, Category.comp_id, mul_comm]

lemma rightTranslation_eq :
    rightTranslation X.hom (domain L₁ L₂) (mul L₁ L₂) (mul_comp L₁ L₂) =
      swapLift L₁ L₂ ≫ L₁.Φ ≫ swap X := by
  apply pullback.hom_ext
  · simp only [rightTranslation, pullback.lift_fst, Category.assoc, swap_fst,
      SelfTranslation.Φ_snd]
    rw [mul, homOfLE_t_eq_swapLift_t]
  · simp [rightTranslation]

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma range_swapLift_subset :
    Set.range (swapLift L₁ L₂).base ⊆ Set.range (L₁.Φ ⁻¹ᵁ L₂.V).ι.base := by
  rintro _ ⟨d, rfl⟩
  obtain ⟨o, ho⟩ := d.2.2
  refine ⟨o, L₁.V.ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, swapLift_ι, Scheme.Hom.comp_apply]
  exact ho

theorem isOpenImmersion_rightTranslation :
    IsOpenImmersion (rightTranslation X.hom (domain L₁ L₂) (mul L₁ L₂) (mul_comp L₁ L₂)) := by
  rw [rightTranslation_eq]
  have : IsOpenImmersion (swapLift L₁ L₂) := by
    have : IsOpenImmersion (swapLift L₁ L₂ ≫ L₁.V.ι) := by rw [swapLift_ι]; infer_instance
    exact IsOpenImmersion.of_comp _ L₁.V.ι
  let g₀ := IsOpenImmersion.lift (L₁.Φ ⁻¹ᵁ L₂.V).ι _ (range_swapLift_subset L₁ L₂)
  have hg₀ : g₀ ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι = swapLift L₁ L₂ := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion g₀ := by
    have : IsOpenImmersion (g₀ ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι) := by rw [hg₀]; infer_instance
    exact IsOpenImmersion.of_comp g₀ (L₁.Φ ⁻¹ᵁ L₂.V).ι
  have := isOpenImmersion_Φ_restrict L₁ L₂
  rw [← hg₀, Category.assoc, ← Category.assoc (L₁.Φ ⁻¹ᵁ L₂.V).ι]
  infer_instance

/-- Every good point is in the image of the left translation. -/
lemma mem_range_leftTranslation {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) :
    x ∈ Set.range (leftTranslation X.hom (domain L₁ L₂) (mul L₁ L₂) (mul_comp L₁ L₂)).base := by
  obtain ⟨y, hy, hgood⟩ := SelfTranslation.exists_Φ_eq_of_isGood e L₁ L₂
    (fun x y => hop₂₁ x y) hx
  let d : (domain L₁ L₂).toScheme := ⟨L₁.V.ι y, mem_domain_of_isGood L₁ L₂ hgood⟩
  have hd : (pullback X.hom X.hom).homOfLE (domain_le L₁ L₂) d = y :=
    L₁.V.ι.isOpenEmbedding.injective (by rw [ι_homOfLE_apply]; rfl)
  refine ⟨d, ?_⟩
  rw [leftTranslation_eq, Scheme.Hom.comp_apply, hd, hy]

/-- Every good point is in the image of the right translation. -/
lemma mem_range_rightTranslation {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) :
    x ∈ Set.range (rightTranslation X.hom (domain L₁ L₂) (mul L₁ L₂) (mul_comp L₁ L₂)).base := by
  obtain ⟨y, hy, hgood⟩ := SelfTranslation.exists_Φ_eq_of_isGood e L₁ L₂
    (fun x y => hop₂₁ x y) (isGood_swap hx)
  let d : (domain L₁ L₂).toScheme :=
    ⟨swap X (L₁.V.ι y), mem_domain_of_isGood L₁ L₂ (isGood_swap hgood)⟩
  have hd : swapLift L₁ L₂ d = y := by
    apply L₁.V.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, swapLift_ι, Scheme.Hom.comp_apply]
    exact swap_swap_apply _
  refine ⟨d, ?_⟩
  rw [rightTranslation_eq, Scheme.Hom.comp_apply, hd, Scheme.Hom.comp_apply, hy, swap_swap_apply]

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
/-- The generic formula for the law, with the components given by equations. -/
lemma mul_gen_of_eq {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K))
    (q : S ⟶ (domain L₁ L₂).toScheme) (x y r : S ⟶ X.left)
    (hx : q ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom = x)
    (hy : q ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom = y) (hr : q ≫ mul L₁ L₂ = r)
    (hxK : x ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (hyK : y ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (hrK : r ≫ X.hom = k ≫ specGenericFibreInclusion R K) :
    bpt e k r hrK = bpt e k x hxK * bpt e k y hyK := by
  subst hx hy hr
  exact mul_gen L₁ L₂ k q (by simpa only [Category.assoc] using hxK)

/-- Pairs `((x, y), (y, z))` of points of the domain. -/
abbrev Q := pullback ((domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
  ((domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom)

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma Q_cond :
    pullback.fst ((domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
        ((domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ (domain L₁ L₂).ι ≫
          pullback.snd X.hom X.hom =
      pullback.snd ((domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
        ((domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ (domain L₁ L₂).ι ≫
          pullback.fst X.hom X.hom :=
  pullback.condition

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma Q_cond_X :
    pullback.fst ((domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
        ((domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ (domain L₁ L₂).ι ≫
          pullback.fst X.hom X.hom ≫ X.hom =
      pullback.snd ((domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
        ((domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ (domain L₁ L₂).ι ≫
          pullback.fst X.hom X.hom ≫ X.hom := by
  calc _ = pullback.fst ((domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
        ((domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ (domain L₁ L₂).ι ≫
          pullback.snd X.hom X.hom ≫ X.hom := by
        rw [pullback.condition (f := X.hom) (g := X.hom)]
    _ = _ := by rw [reassoc_of% Q_cond L₁ L₂]

/-- `((x, y), (y, z)) ↦ (x y, z)`. -/
def α₁ : Q L₁ L₂ ⟶ pullback X.hom X.hom :=
  pullback.lift (pullback.fst _ _ ≫ mul L₁ L₂)
    (pullback.snd _ _ ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom) (by
      rw [Category.assoc, mul_comp, Q_cond_X]
      simp only [Category.assoc]
      rw [pullback.condition (f := X.hom) (g := X.hom)])

/-- `((x, y), (y, z)) ↦ (x, y z)`. -/
def α₂ : Q L₁ L₂ ⟶ pullback X.hom X.hom :=
  pullback.lift (pullback.fst _ _ ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom)
    (pullback.snd _ _ ≫ mul L₁ L₂) (by
      rw [Category.assoc, Category.assoc, Q_cond_X, Category.assoc, mul_comp])

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma α₁_fst : α₁ L₁ L₂ ≫ pullback.fst X.hom X.hom = pullback.fst _ _ ≫ mul L₁ L₂ :=
  pullback.lift_fst _ _ _

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma α₁_snd : α₁ L₁ L₂ ≫ pullback.snd X.hom X.hom =
    pullback.snd _ _ ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom :=
  pullback.lift_snd _ _ _

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma α₂_fst : α₂ L₁ L₂ ≫ pullback.fst X.hom X.hom =
    pullback.fst _ _ ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom :=
  pullback.lift_fst _ _ _

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma α₂_snd : α₂ L₁ L₂ ≫ pullback.snd X.hom X.hom = pullback.snd _ _ ≫ mul L₁ L₂ :=
  pullback.lift_snd _ _ _

/-- The open subscheme where both products are defined. -/
def assocDomain : (Q L₁ L₂).Opens := α₁ L₁ L₂ ⁻¹ᵁ domain L₁ L₂ ⊓ α₂ L₁ L₂ ⁻¹ᵁ domain L₁ L₂

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma assocDomain_le₁ : assocDomain L₁ L₂ ≤ α₁ L₁ L₂ ⁻¹ᵁ domain L₁ L₂ := inf_le_left

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
lemma assocDomain_le₂ : assocDomain L₁ L₂ ≤ α₂ L₁ L₂ ⁻¹ᵁ domain L₁ L₂ := inf_le_right

/-- `((x, y), (y, z)) ↦ (x y, z)` as a point of the domain. -/
def β₁ : (assocDomain L₁ L₂).toScheme ⟶ (domain L₁ L₂).toScheme :=
  (Q L₁ L₂).homOfLE (assocDomain_le₁ L₁ L₂) ≫ (α₁ L₁ L₂ ∣_ domain L₁ L₂)

/-- `((x, y), (y, z)) ↦ (x, y z)` as a point of the domain. -/
def β₂ : (assocDomain L₁ L₂).toScheme ⟶ (domain L₁ L₂).toScheme :=
  (Q L₁ L₂).homOfLE (assocDomain_le₂ L₁ L₂) ≫ (α₂ L₁ L₂ ∣_ domain L₁ L₂)

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma β₁_ι : β₁ L₁ L₂ ≫ (domain L₁ L₂).ι = (assocDomain L₁ L₂).ι ≫ α₁ L₁ L₂ := by
  rw [β₁, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

omit [IsFractionRing R K] [Smooth X.hom] [IsSeparated X.hom] in
@[reassoc (attr := simp)]
lemma β₂_ι : β₂ L₁ L₂ ≫ (domain L₁ L₂).ι = (assocDomain L₁ L₂).ι ≫ α₂ L₁ L₂ := by
  rw [β₂, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

lemma β₁_mul_eq_β₂_mul : β₁ L₁ L₂ ≫ mul L₁ L₂ = β₂ L₁ L₂ ≫ mul L₁ L₂ := by
  apply ext_of_generic R K
    (t := (assocDomain L₁ L₂).ι ≫ pullback.fst _ _ ≫ (domain L₁ L₂).ι ≫
      pullback.fst X.hom X.hom ≫ X.hom) (f := X.hom)
  · simp [mul_comp, α₁]
  · simp [mul_comp, α₂]
  intro S k p hp
  set a := p ≫ (assocDomain L₁ L₂).ι ≫ pullback.fst _ _ with ha
  set c := p ≫ (assocDomain L₁ L₂).ι ≫ pullback.snd _ _ with hc
  have hac : a ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom =
      c ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom := by
    rw [ha, hc]; simp only [Category.assoc]; rw [Q_cond]
  have hxK : (a ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by
    rw [ha]; simpa only [Category.assoc] using hp
  have hyK : (a ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc]; rw [← pullback.condition]
    simpa only [Category.assoc] using hxK
  have hy'K : (c ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by rw [← hac]; exact hyK
  have hzK : (c ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom) ≫ X.hom =
      k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc]; rw [← pullback.condition]
    simpa only [Category.assoc] using hy'K
  have hamK : (a ≫ mul L₁ L₂) ≫ X.hom = k ≫ specGenericFibreInclusion R K := by
    rw [Category.assoc, mul_comp]; simpa only [Category.assoc] using hxK
  have hcmK : (c ≫ mul L₁ L₂) ≫ X.hom = k ≫ specGenericFibreInclusion R K := by
    rw [Category.assoc, mul_comp]; simpa only [Category.assoc] using hy'K
  have hLK : (p ≫ β₁ L₁ L₂ ≫ mul L₁ L₂) ≫ X.hom = k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc, mul_comp, β₁_ι_assoc, α₁_fst_assoc]
    simpa only [ha, Category.assoc] using hxK
  have hRK : (p ≫ β₂ L₁ L₂ ≫ mul L₁ L₂) ≫ X.hom = k ≫ specGenericFibreInclusion R K := by
    simp only [Category.assoc, mul_comp, β₂_ι_assoc, α₂_fst_assoc]
    simpa only [ha, Category.assoc] using hxK
  have e1 := mul_gen_of_eq L₁ L₂ k (p ≫ β₁ L₁ L₂) (a ≫ mul L₁ L₂)
    (c ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom) _
    (by simp only [ha, Category.assoc, β₁_ι_assoc, α₁_fst])
    (by simp only [hc, Category.assoc, β₁_ι_assoc, α₁_snd]) (Category.assoc _ _ _)
    hamK hzK hLK
  have e2 := mul_gen_of_eq L₁ L₂ k a _ _ (a ≫ mul L₁ L₂) rfl rfl rfl hxK hyK hamK
  have e3 := mul_gen_of_eq L₁ L₂ k (p ≫ β₂ L₁ L₂)
    (a ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom) (c ≫ mul L₁ L₂) _
    (by simp only [ha, Category.assoc, β₂_ι_assoc, α₂_fst])
    (by simp only [hc, Category.assoc, β₂_ι_assoc, α₂_snd]) (Category.assoc _ _ _)
    hxK hcmK hRK
  have e4 := mul_gen_of_eq L₁ L₂ k c _ _ (c ≫ mul L₁ L₂) hac.symm rfl rfl hyK hzK hcmK
  refine eq_of_bpt_eq e k hLK hRK ?_
  rw [e1, e2, e3, e4, mul_assoc]

/-- Associativity of the law on all `T`-valued points where both products are defined. -/
theorem assoc_law (T : Scheme.{u}) (a b c d : T ⟶ (domain L₁ L₂).toScheme)
    (h1 : a ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom =
      c ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom)
    (h2 : b ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom = a ≫ mul L₁ L₂)
    (h3 : b ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom =
      c ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom)
    (h4 : d ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom =
      a ≫ (domain L₁ L₂).ι ≫ pullback.fst X.hom X.hom)
    (h5 : d ≫ (domain L₁ L₂).ι ≫ pullback.snd X.hom X.hom = c ≫ mul L₁ L₂) :
    b ≫ mul L₁ L₂ = d ≫ mul L₁ L₂ := by
  let φ : T ⟶ Q L₁ L₂ := pullback.lift a c (by simpa only [Category.assoc] using h1)
  have hφ₁ : φ ≫ α₁ L₁ L₂ = b ≫ (domain L₁ L₂).ι := by
    apply pullback.hom_ext
    · simp only [φ, Category.assoc, α₁_fst, pullback.lift_fst_assoc]; exact h2.symm
    · simp only [φ, Category.assoc, α₁_snd, pullback.lift_snd_assoc]; exact h3.symm
  have hφ₂ : φ ≫ α₂ L₁ L₂ = d ≫ (domain L₁ L₂).ι := by
    apply pullback.hom_ext
    · simp only [φ, Category.assoc, α₂_fst, pullback.lift_fst_assoc]; exact h4.symm
    · simp only [φ, Category.assoc, α₂_snd, pullback.lift_snd_assoc]; exact h5.symm
  have hrange : Set.range φ.base ⊆ Set.range (assocDomain L₁ L₂).ι.base := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · change α₁ L₁ L₂ (φ t) ∈ domain L₁ L₂
      rw [← Scheme.Hom.comp_apply, hφ₁, Scheme.Hom.comp_apply]
      exact (b t).2
    · change α₂ L₁ L₂ (φ t) ∈ domain L₁ L₂
      rw [← Scheme.Hom.comp_apply, hφ₂, Scheme.Hom.comp_apply]
      exact (d t).2
  let ψ := IsOpenImmersion.lift (assocDomain L₁ L₂).ι φ hrange
  have hψ : ψ ≫ (assocDomain L₁ L₂).ι = φ := IsOpenImmersion.lift_fac _ _ _
  have hb : b = ψ ≫ β₁ L₁ L₂ := by
    rw [← cancel_mono (domain L₁ L₂).ι, Category.assoc, β₁_ι, reassoc_of% hψ, hφ₁]
  have hd : d = ψ ≫ β₂ L₁ L₂ := by
    rw [← cancel_mono (domain L₁ L₂).ι, Category.assoc, β₂_ι, reassoc_of% hψ, hφ₂]
  rw [hb, hd, Category.assoc, Category.assoc, β₁_mul_eq_β₂_mul]

/-- The birational group law on `X`. -/
def birationalGroupLaw : BirationalGroupLaw X.hom where
  domain := domain L₁ L₂
  mul := mul L₁ L₂
  mul_comp := mul_comp L₁ L₂
  domain_dense := fibreGenerizationDense_of_isGood fun _ hx => mem_domain_of_isGood L₁ L₂ hx
  isOpenImmersion_leftTranslation := isOpenImmersion_leftTranslation L₁ L₂
  leftTranslation_dense :=
    fibreGenerizationDense_of_isGood fun _ hx => mem_range_leftTranslation L₁ L₂ hx
  isOpenImmersion_rightTranslation := isOpenImmersion_rightTranslation L₁ L₂
  rightTranslation_dense :=
    fibreGenerizationDense_of_isGood fun _ hx => mem_range_rightTranslation L₁ L₂ hx
  assoc := assoc_law L₁ L₂

variable (e) in
/-- A model with the translation extension property carries a birational group law which is
defined on the whole generic fibre of `X ×_R X`, whose universal translations map onto the
generic fibre, and which is the group law of `B` on the generic fibre. -/
theorem exists_birationalGroupLaw (hTE : TranslationExtensionProperty R K B X e) :
    ∃ m : BirationalGroupLaw X.hom,
      (∀ p : ↑(pullback X.hom X.hom),
        (pullback.fst X.hom X.hom ≫ X.hom).base p ≠ IsLocalRing.closedPoint R →
          p ∈ m.domain ∧
          p ∈ Set.range (leftTranslation X.hom m.domain m.mul m.mul_comp).base ∧
          p ∈ Set.range (rightTranslation X.hom m.domain m.mul m.mul_comp).base) ∧
      ∀ (S : Scheme.{u}) (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ m.domain.toScheme)
        (hq : q ≫ m.domain.ι ≫ pullback.fst X.hom X.hom ≫ X.hom =
          k ≫ specGenericFibreInclusion R K),
        bpt e k (q ≫ m.mul) (by rw [Category.assoc, m.mul_comp, hq]) =
          bpt e k (q ≫ m.domain.ι ≫ pullback.fst X.hom X.hom)
              (by simpa only [Category.assoc] using hq) *
            bpt e k (q ≫ m.domain.ι ≫ pullback.snd X.hom X.hom)
              (by
                simp only [Category.assoc]
                rw [← pullback.condition]
                simpa only [Category.assoc] using hq) := by
  obtain ⟨L₁⟩ := exists_selfTranslation e hTE (𝟙 B.X)
  obtain ⟨L₂⟩ := exists_selfTranslation e hTE ι[B.X]
  refine ⟨birationalGroupLaw L₁ L₂, fun p hp => ⟨mem_domain_of_isGood L₁ L₂ (Or.inl hp),
    mem_range_leftTranslation L₁ L₂ (Or.inl hp), mem_range_rightTranslation L₁ L₂ (Or.inl hp)⟩,
    fun S k q hq => mul_gen L₁ L₂ k q hq⟩

end Langlands.AbelianScheme.TranslationExtension
