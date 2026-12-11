import Langlands.Geometry.EtaleFirstLegFrobeniusContraction
import Langlands.Geometry.ModelFrobeniusStalkContraction
import WeilConjectures.AlgebraicGeometry.Sites.EtaleTopologicalInvariance.Section

/-! # Isolating a rational point in an étale fibre by a support open -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At a rational point of an étale morphism to a separated scheme over a field, there is a
source open whose fibre over the image rational point is the given reduced point. -/
theorem exists_isPullback_supportOpen_of_etale {k : Type u} [Field k]
    {Y X : Over (Spec (.of k))} [IsSeparated X.hom] (f : Y ⟶ X) [Etale f.left]
    (y : RationalPoint Y) :
    ∃ (W : Y.left.Opens) (z : Spec (.of k) ⟶ W.toScheme),
      z ≫ W.ι = y.left ∧
      IsPullback z (𝟙 (Spec (.of k))) (W.ι ≫ f.left) (y.left ≫ f.left) := by
  let x := y.left ≫ f.left
  let B := pullback f.left x
  let r : B ⟶ Y.left := pullback.fst f.left x
  let b : B ⟶ Spec (.of k) := pullback.snd f.left x
  let w : Spec (.of k) ⟶ B := pullback.lift y.left (𝟙 _) (by simp [x])
  have hrw : w ≫ r = y.left := pullback.lift_fst _ _ _
  have hbw : w ≫ b = 𝟙 (Spec (.of k)) := pullback.lift_snd _ _ _
  have hx : x ≫ X.hom = 𝟙 (Spec (.of k)) := Over.w (y ≫ f)
  let : IsClosedImmersion x := IsClosedImmersion.of_section_of_isSeparated X.hom x hx
  let : IsClosedImmersion r :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback f.left x).flip
      inferInstance
  let : Etale b :=
    MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback f.left x) inferInstance
  let : IsOpenImmersion w := IsOpenImmersion.of_section_of_etale b w hbw
  let W : Y.left.Opens := ⟨(r '' (Set.range w)ᶜ)ᶜ,
    (r.isClosedEmbedding.isClosedMap _ w.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  have hW : r ⁻¹' (W : Set Y.left) = Set.range w := by
    change r ⁻¹' (r '' (Set.range w)ᶜ)ᶜ = _
    rw [Set.preimage_compl, Set.preimage_image_eq _ r.isClosedEmbedding.injective, compl_compl]
  have hrange : Set.range y.left ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [← hrw, Scheme.Hom.comp_apply]
    change w t ∈ r ⁻¹' (W : Set Y.left)
    rw [hW]
    exact ⟨t, rfl⟩
  let z := IsOpenImmersion.lift W.ι y.left hrange
  have hz : z ≫ W.ι = y.left := IsOpenImmersion.lift_fac _ _ _
  have hpb : IsPullback z w W.ι r :=
    IsOpenImmersion.isPullback z w W.ι r (hrw.trans hz.symm) (by
      rw [Scheme.Opens.opensRange_ι]
      exact TopologicalSpace.Opens.ext hW)
  refine ⟨W, z, hz, ?_⟩
  have hfull : IsPullback z (w ≫ b) (W.ι ≫ f.left) x :=
    hpb.paste_vert (IsPullback.of_hasPullback f.left x)
  rw [hbw] at hfull
  exact hfull

/-- A fixed rational point of a correspondence with étale first leg and a positive model
Frobenius twist in the second leg admits a contracting support restriction. -/
theorem Correspondence.exists_isContractingAt_restrictSupport_of_etale_frobenius
    {k₀ k : Type u} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {c : Correspondence ℓ K} [Etale c.c₁.left] {d : c.C ⟶ X} {m : ℕ}
    (hm : 1 ≤ m) (h₂ : c.c₂ = d ≫ frobeniusIterate Φ m) (y : c.FixedRationalPoints) :
    ∃ (W : c.C.left.Opens) (z : RationalPoint (c.restrictSupport W).C),
      z ≫ c.supportOpenInclusion W = y.1 ∧ (c.restrictSupport W).IsContractingAt z := by
  obtain ⟨W, z₀, hz₀, hsq⟩ := exists_isPullback_supportOpen_of_etale c.c₁ y.1
  let c' := c.restrictSupport W
  let j := c.supportOpenInclusion W
  let z : RationalPoint c'.C := Over.homMk z₀ (by
    change z₀ ≫ W.ι ≫ c.C.hom = 𝟙 (Spec (.of k))
    rw [← Category.assoc, hz₀, Over.w y.1]
    rfl)
  have hz : z ≫ j = y.1 := Over.OverMorphism.ext hz₀
  have hfixed : z ≫ c'.c₁ = z ≫ c'.c₂ := by
    change z ≫ j ≫ c.c₁ = z ≫ j ≫ c.c₂
    simpa only [← Category.assoc, hz] using y.2
  have hsq' : IsPullback z (𝟙 (point k)) c'.c₁ (z ≫ c'.c₁) := by
    refine IsPullback.of_map (Over.forget _) (by simp) ?_
    change IsPullback z₀ (𝟙 (Spec (.of k))) (W.ι ≫ c.c₁.left) (z₀ ≫ W.ι ≫ c.c₁.left)
    rw [← Category.assoc, hz₀]
    exact hsq
  let : Etale c'.c₁.left := inferInstanceAs (Etale (W.ι ≫ c.c₁.left))
  have h₂' : c'.c₂.left = (W.ι ≫ d.left) ≫ (frobeniusIterate Φ m).left := by
    change W.ι ≫ c.c₂.left = _
    rw [show c.c₂.left = d.left ≫ (frobeniusIterate Φ m).left from
      congrArg (fun f : c.C ⟶ X ↦ f.left) h₂, Category.assoc]
  refine ⟨W, z, hz, hfixed, hsq', 1, le_rfl, ?_⟩
  let t := z.left (default : Spec (.of k))
  let contracts (g : c'.C.left ⟶ X.left) :=
    (IsLocalRing.maximalIdeal (X.left.presheaf.stalk (g t))).map (g.stalkMap t).hom ≤
      ((IsLocalRing.maximalIdeal (X.left.presheaf.stalk (c'.c₁.left t))).map
        (c'.c₁.left.stalkMap t).hom) ^ 2
  simp only [pow_one]
  change contracts c'.c₂.left
  rw [h₂']
  exact map_maximalIdeal_stalkMap_etale_frobenius hΦ c'.c₁.left (W.ι ≫ d.left) hm t

/-- Each fixed rational point admits a support open on which the Frobenius twist
is contracting at the lifted point. -/
def EtaleSupportOpenContractionStatement : Prop :=
  ∀ {k₀ k : Type u} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (_hΦ : IsModelFrobenius Φ f₀ p) {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {c : Correspondence ℓ K} [Etale c.c₁.left] {d : c.C ⟶ X} {m : ℕ}
    (_hm : 1 ≤ m) (_h₂ : c.c₂ = d ≫ frobeniusIterate Φ m) (y : c.FixedRationalPoints),
    ∃ (W : c.C.left.Opens) (z : RationalPoint (c.restrictSupport W).C),
      z ≫ c.supportOpenInclusion W = y.1 ∧ (c.restrictSupport W).IsContractingAt z

theorem etaleSupportOpenContraction : EtaleSupportOpenContractionStatement.{u} := by
  intro k₀ k _ _ _ _ _ ℓ _ _ _ X _ _ _ X₀ f₀ p Φ hΦ K c _ d m hm h₂ y
  exact Correspondence.exists_isContractingAt_restrictSupport_of_etale_frobenius hΦ hm h₂ y

end AlgebraicGeometry.ProEtale.CondensedRing
