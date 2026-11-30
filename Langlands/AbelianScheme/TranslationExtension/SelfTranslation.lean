import Langlands.AbelianScheme.TranslationExtension.Fibres
import Langlands.AbelianScheme.TranslationExtension.PartialInverse

/-! # Translations of a model with the translation extension property by its own points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.TranslationExtension

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {B : AbelianScheme (Spec (CommRingCat.of K))} {X : Over (Spec (CommRingCat.of R))}
  (e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj X)

/-- The point of `B` corresponding under `e` to a point of `X` over `Spec K`. -/
def bpt {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ X.left)
    (hq : q ≫ X.hom = k ≫ specGenericFibreInclusion R K) : Over.mk k ⟶ B.X :=
  kpt X k q hq ≫ e.inv

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma bpt_congr {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K)) {q q' : S ⟶ X.left}
    (h : q = q') (hq : q ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (hq' : q' ≫ X.hom = k ≫ specGenericFibreInclusion R K) :
    bpt e k q hq = bpt e k q' hq' := by
  subst h; rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma eq_of_bpt_eq {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K)) {q q' : S ⟶ X.left}
    (hq : q ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (hq' : q' ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (h : bpt e k q hq = bpt e k q' hq') : q = q' := by
  have h' : kpt X k q hq = kpt X k q' hq' := (cancel_mono e.inv).mp h
  have := congrArg (fun φ => φ.left ≫ pullback.fst X.hom (specGenericFibreInclusion R K)) h'
  simpa only [kpt_left_fst] using this

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma bpt_comp {S S' : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ X.left)
    (hq : q ≫ X.hom = k ≫ specGenericFibreInclusion R K) (g : S' ⟶ S) :
    Over.homMk (U := Over.mk (g ≫ k)) (V := Over.mk k) g rfl ≫ bpt e k q hq =
      bpt e (g ≫ k) (g ≫ q) (by rw [Category.assoc, hq, Category.assoc]) := by
  rw [bpt, bpt, ← Category.assoc, kpt_comp]

/-- The data of an extension of the generic-fibre morphism `(x, y) ↦ op x y` of `X ×_R X` to
`X`, as given by the translation extension property for `Z = X`. -/
structure SelfTranslation
    (op : ∀ {S : Over (Spec (CommRingCat.of K))}, (S ⟶ B.X) → (S ⟶ B.X) → (S ⟶ B.X)) where
  /-- The domain. -/
  V : (pullback X.hom X.hom).Opens
  /-- The extension. -/
  t : SchemeHomOver (V.ι ≫ pullback.fst X.hom X.hom ≫ X.hom) X.hom
  mem_of_ne : ∀ x : ↑(pullback X.hom X.hom),
    (pullback.fst X.hom X.hom ≫ X.hom).base x ≠ IsLocalRing.closedPoint R → x ∈ V
  meets : ∀ C ∈ irreducibleComponents
      {x : ↑(pullback X.hom X.hom) //
        (pullback.fst X.hom X.hom ≫ X.hom).base x = IsLocalRing.closedPoint R},
    ∃ x ∈ C, x.1 ∈ V
  flat : Flat (pullback.lift (V.ι ≫ pullback.fst X.hom X.hom) t.1
    (by rw [t.2, Category.assoc]) : V.toScheme ⟶ pullback X.hom X.hom)
  gen : ∀ (S : Scheme.{u}) (k : S ⟶ Spec (CommRingCat.of K)) (p : S ⟶ V.toScheme)
    (hp : p ≫ V.ι ≫ pullback.fst X.hom X.hom ≫ X.hom = k ≫ specGenericFibreInclusion R K),
    bpt e k (p ≫ t.1) (by rw [Category.assoc, t.2, hp]) =
      op (bpt e k (p ≫ V.ι ≫ pullback.fst X.hom X.hom) (by simpa only [Category.assoc] using hp))
        (bpt e k (p ≫ V.ι ≫ pullback.snd X.hom X.hom)
          (by
            simp only [Category.assoc]
            rw [← pullback.condition]
            simpa only [Category.assoc] using hp))

/-- The translation extension property gives the extension of `(x, y) ↦ a(x) · y`. -/
theorem exists_selfTranslation (hTE : TranslationExtensionProperty R K B X e)
    [Smooth X.hom] (a : B.X ⟶ B.X) :
    Nonempty (SelfTranslation e (fun x y => (x ≫ a) * y)) := by
  obtain ⟨V, t, h1, h2, h3, h4⟩ := hTE X.left X.hom inferInstance (e.inv ≫ a)
  refine ⟨⟨V, t, h1, h2, h3, fun S k p hp => ?_⟩⟩
  have h := h4 S k p hp
  rw [bpt, kpt_congr X k h _ (by rw [← h, Category.assoc, t.2, hp]), ← eq_kpt]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

namespace SelfTranslation

variable {e}
variable {op : ∀ {S : Over (Spec (CommRingCat.of K))}, (S ⟶ B.X) → (S ⟶ B.X) → (S ⟶ B.X)}
  (L : SelfTranslation e op)

/-- The translation `(x, y) ↦ (x, t(x, y))` on the domain. -/
def Φ : L.V.toScheme ⟶ pullback X.hom X.hom :=
  pullback.lift (L.V.ι ≫ pullback.fst X.hom X.hom) L.t.1 (by rw [L.t.2, Category.assoc])

omit [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma Φ_fst : L.Φ ≫ pullback.fst X.hom X.hom = L.V.ι ≫ pullback.fst X.hom X.hom :=
  pullback.lift_fst _ _ _

omit [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma Φ_snd : L.Φ ≫ pullback.snd X.hom X.hom = L.t.1 :=
  pullback.lift_snd _ _ _

instance : Flat L.Φ := L.flat

omit [IsFractionRing R K] in
/-- The generic formula, with the components given by equations. -/
lemma gen_of_eq {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ L.V.toScheme)
    (x y r : S ⟶ X.left) (hx : q ≫ L.V.ι ≫ pullback.fst X.hom X.hom = x)
    (hy : q ≫ L.V.ι ≫ pullback.snd X.hom X.hom = y) (hr : q ≫ L.t.1 = r)
    (hxK : x ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (hyK : y ≫ X.hom = k ≫ specGenericFibreInclusion R K)
    (hrK : r ≫ X.hom = k ≫ specGenericFibreInclusion R K) :
    bpt e k r hrK = op (bpt e k x hxK) (bpt e k y hyK) := by
  subst hx hy hr
  exact L.gen S k q (by simpa only [Category.assoc] using hxK)

end SelfTranslation

/-- If `op₂ x (op₁ x y) = y`, the translations of two self-translation data are inverse to
each other where the composite is defined. -/
theorem SelfTranslation.restrict_comp_eq
    {op₁ op₂ : ∀ {S : Over (Spec (CommRingCat.of K))}, (S ⟶ B.X) → (S ⟶ B.X) → (S ⟶ B.X)}
    (L₁ : SelfTranslation e op₁) (L₂ : SelfTranslation e op₂)
    (hop : ∀ {S : Over (Spec (CommRingCat.of K))} (x y : S ⟶ B.X), op₂ x (op₁ x y) = y)
    [Smooth X.hom] [IsSeparated X.hom] :
    L₁.Φ ∣_ L₂.V ≫ L₂.Φ = (L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.V.ι := by
  apply ext_of_generic R K (t := (L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.V.ι ≫ pullback.fst X.hom X.hom ≫ X.hom)
    (f := pullback.fst X.hom X.hom ≫ X.hom)
  · simp only [Category.assoc, morphismRestrict_ι_assoc, SelfTranslation.Φ_fst_assoc]
  · simp only [Category.assoc]
  intro S k p hp
  apply pullback.hom_ext
  · simp only [Category.assoc, morphismRestrict_ι_assoc, SelfTranslation.Φ_fst]
  · simp only [Category.assoc, SelfTranslation.Φ_snd]
    have hpK : (p ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.V.ι ≫ pullback.fst X.hom X.hom) ≫ X.hom =
        k ≫ specGenericFibreInclusion R K := by simpa only [Category.assoc] using hp
    have hp2K : (p ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.V.ι ≫ pullback.snd X.hom X.hom) ≫ X.hom =
        k ≫ specGenericFibreInclusion R K := by
      simp only [Category.assoc]; rw [← pullback.condition]; simpa only [Category.assoc] using hp
    have hrK : (p ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι ≫ L₁.t.1) ≫ X.hom =
        k ≫ specGenericFibreInclusion R K := by
      simp only [Category.assoc]; rw [L₁.t.2]; simpa only [Category.assoc] using hp
    have hLK : (p ≫ L₁.Φ ∣_ L₂.V ≫ L₂.t.1) ≫ X.hom = k ≫ specGenericFibreInclusion R K := by
      simp only [Category.assoc]; rw [L₂.t.2]
      simp only [morphismRestrict_ι_assoc, SelfTranslation.Φ_fst_assoc]
      simpa only [Category.assoc] using hp
    have e2 := L₂.gen_of_eq k (p ≫ L₁.Φ ∣_ L₂.V) _ _ _
      (by simp only [Category.assoc, morphismRestrict_ι_assoc, SelfTranslation.Φ_fst])
      (by simp only [Category.assoc, morphismRestrict_ι_assoc, SelfTranslation.Φ_snd])
      (Category.assoc _ _ _) hpK hrK hLK
    have e1 := L₁.gen_of_eq k (p ≫ (L₁.Φ ⁻¹ᵁ L₂.V).ι) _ _ _
      (by simp only [Category.assoc]) (by simp only [Category.assoc]) (Category.assoc _ _ _)
      hpK hp2K hrK
    exact eq_of_bpt_eq e k hLK hp2K (by rw [e2, e1, hop])

namespace SelfTranslation

variable {e}
variable {op : ∀ {S : Over (Spec (CommRingCat.of K))}, (S ⟶ B.X) → (S ⟶ B.X) → (S ⟶ B.X)}
  (L : SelfTranslation e op)

omit [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma Φ_pT : L.Φ ≫ pullback.fst X.hom X.hom ≫ X.hom =
    L.V.ι ≫ pullback.fst X.hom X.hom ≫ X.hom := by
  rw [Φ_fst_assoc]

omit [IsFractionRing R K] in
lemma Φ_pT_apply (y : L.V.toScheme) :
    (pullback.fst X.hom X.hom ≫ X.hom).base (L.Φ y) =
      (pullback.fst X.hom X.hom ≫ X.hom).base (L.V.ι y) := by
  have := congrArg (fun g => g.base y) L.Φ_pT
  simpa only [Scheme.Hom.comp_base, TopCat.comp_app] using this

omit [IsFractionRing R K] in
/-- Good points of `X ×_R X` lie in the domain. -/
lemma mem_V_of_isGood {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) : x ∈ L.V :=
  isGood_mem_of_components L.V L.mem_of_ne L.meets hx

omit [IsFractionRing R K] in
/-- The translation maps good points to good points. -/
lemma isGood_Φ {y : L.V.toScheme} (hy : IsGood (pullback.fst X.hom X.hom ≫ X.hom) (L.V.ι y)) :
    IsGood (pullback.fst X.hom X.hom ≫ X.hom) (L.Φ y) :=
  isGood_map_of_flat L.Φ (L.Φ_pT) (isGood_ι_of_isGood L.V hy)

end SelfTranslation

omit [IsFractionRing R K] in
/-- The point of an open subscheme over a point of the open subset. -/
lemma Scheme.Opens.ι_mk {T : Scheme.{u}} (U : T.Opens) (x : T) (hx : x ∈ U) :
    U.ι (⟨x, hx⟩ : U.toScheme) = x := rfl

/-- For inverse self-translations, every good point is the image under the first translation
of a point of its domain lying over a good point. -/
theorem SelfTranslation.exists_Φ_eq_of_isGood
    {op₁ op₂ : ∀ {S : Over (Spec (CommRingCat.of K))}, (S ⟶ B.X) → (S ⟶ B.X) → (S ⟶ B.X)}
    (L₁ : SelfTranslation e op₁) (L₂ : SelfTranslation e op₂)
    (hop : ∀ {S : Over (Spec (CommRingCat.of K))} (x y : S ⟶ B.X), op₁ x (op₂ x y) = y)
    [Smooth X.hom] [IsSeparated X.hom] {x : ↑(pullback X.hom X.hom)}
    (hx : IsGood (pullback.fst X.hom X.hom ≫ X.hom) x) :
    ∃ y : L₁.V.toScheme, L₁.Φ y = x ∧ IsGood (pullback.fst X.hom X.hom ≫ X.hom) (L₁.V.ι y) := by
  let x₂ : L₂.V.toScheme := ⟨x, L₂.mem_V_of_isGood hx⟩
  have hgood : IsGood (pullback.fst X.hom X.hom ≫ X.hom) (L₂.Φ x₂) := L₂.isGood_Φ hx
  have hmem : L₂.Φ x₂ ∈ L₁.V := L₁.mem_V_of_isGood hgood
  let x'' : (L₂.Φ ⁻¹ᵁ L₁.V).toScheme := ⟨x₂, hmem⟩
  have h := SelfTranslation.restrict_comp_eq e L₂ L₁ hop
  have h1 := congrArg (fun g => g.base x'') h
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h1
  have h2 := congrArg (fun g => g.base x'') (morphismRestrict_ι L₂.Φ L₁.V)
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h2
  refine ⟨(L₂.Φ ∣_ L₁.V) x'', h1, ?_⟩
  rw [h2]
  exact hgood


end Langlands.AbelianScheme.TranslationExtension
