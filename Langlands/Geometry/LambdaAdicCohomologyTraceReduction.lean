import Langlands.Cohomology.DivisibleSystem.SmoothRationalLimit
import Langlands.Geometry.LambdaAdicCoherentComparisonInputs
import Langlands.Geometry.ProEtaleTorsorTracePullback
import Langlands.Geometry.EtaleCohomologyDerivedCategoryIndependence

/-!
# The torsor trace field of the cohomology comparison

`CohomologyComparison` asks for cohomology isomorphisms compatible with proper pullback, with
proper endomorphisms, and with the trace along finite geometric torsors. This module shows that
the last two fields follow from the first: `CohomologyPullbackComparison` asks only for the
isomorphisms and their compatibility with proper pullback (for the standard derived categories
of étale module sheaves), and `CohomologyPullbackComparison.toCohomologyComparison` builds a
`CohomologyComparison` from it together with `ProEtaleTorsorTracePullback`, the pro-étale
identity "trace followed by pullback is the sum of the deck pullbacks".

`CohomologyComparisonTraceReductionStatement` packages this as an implication between the
statements in the setting of `CoherentComparisonStatement`, and
`cohomologyComparisonTraceReduction` proves it.
-/

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

section Additive

/-- `limMap` of a sum of natural transformations is the sum of the `limMap`s. -/
theorem limMap_add_of_nat {𝒪 : Type u} [CommRing 𝒪] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪}
    (f g : F ⟶ G) : limMap (f + g) = limMap f + limMap g := by
  apply limit.hom_ext
  intro j
  simp [Preadditive.add_comp]

instance {𝒪 : Type u} [CommRing 𝒪] (K : Type u) [Field K] [Algebra 𝒪 K] :
    (lambdaModules (𝒪 := 𝒪) K).Additive where
  map_add {F G f g} := by
    ext1
    change (limMap (f + g)).hom.baseChange K =
      (limMap f).hom.baseChange K + (limMap g).hom.baseChange K
    rw [limMap_add_of_nat, ModuleCat.hom_add, LinearMap.baseChange_add]

instance (R : Type) [Ring R] : (ModuleCat.uliftFunctor.{u + 1, u, 0} R).Additive where
  map_add := by
    intros
    ext
    rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)

instance : (extendedLambdaModules P).Additive := by
  unfold extendedLambdaModules
  infer_instance

instance (Ω : Type u) [Field Ω] [Fact (ringChar Ω ≠ ℓ)] (i : ℤ) :
    (pointGrade ℓ Ω i).Additive where
  map_add {M N f g} := by
    change (gradedHom ℓ Ω (-i)).map (f + g).hom =
      (gradedHom ℓ Ω (-i)).map f.hom + (gradedHom ℓ Ω (-i)).map g.hom
    rw [← Functor.map_add]
    rfl

end Additive

section Coherence

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] {P : CoefficientPresentation ℓ 𝒪 K}
variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The pullback isomorphisms of realization data along equal morphisms agree, up to the
identification of the two pulled back systems. -/
theorem RealizationData.pullbackIso_hom_app_congr (D : RealizationData P (Ω := Ω))
    {X Y : SeparatedFiniteType Ω} {f g : Y.base ⟶ X.base} (h : f = g)
    (S : LisseSystems 𝒪 X.base.left) :
    (D.pullbackIso f).hom.app S =
      eqToHom (by rw [h]) ≫ (D.pullbackIso g).hom.app S ≫
        (D.realize Y).map (ObjectProperty.homMk
          (X := (D.pull g.left).obj S) (Y := (D.pull f.left).obj S)
          (Functor.whiskerLeft S.obj
            (inverseImageCongr 𝒪 (congrArg CommaMorphism.left h)).inv)) := by
  subst h
  rw [inverseImageCongr_refl]
  have h1 : ObjectProperty.homMk (X := (D.pull f.left).obj S) (Y := (D.pull f.left).obj S)
      (Functor.whiskerLeft S.obj (Iso.refl (inverseImage f.left 𝒪)).inv) = 𝟙 _ := by
    ext n : 3
    simp
    rfl
  rw [h1, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rw [eqToHom_refl, Category.id_comp]

/-- For `f ≫ g = k`, the composite of the pullback isomorphisms of `g` and `k` with the
composition isomorphism of ordinary pullbacks is the pullback isomorphism of `f`, followed by
the coefficient identification `f^* g^* S ≅ k^* S`. -/
theorem RealizationData.pullbackIso_comp_congr (D : RealizationData P (Ω := Ω))
    {X Y Z : SeparatedFiniteType Ω} (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base)
    {k : Z.base ⟶ X.base} (h : f ≫ g = k) (S : LisseSystems 𝒪 X.base.left) :
    (ordinaryPullback ℓ f).map ((D.pullbackIso g).inv.app S) ≫
        (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).inv.app
          ((D.realize X).obj S) ≫
        eqToHom (by rw [h]; rfl) ≫ (D.pullbackIso k).hom.app S =
      (D.pullbackIso f).hom.app ((D.pull g.left).obj S) ≫
        (D.realize Z).map (ObjectProperty.homMk
          (X := (D.pull f.left).obj ((D.pull g.left).obj S)) (Y := (D.pull k.left).obj S)
          (Functor.whiskerLeft S.obj ((inverseImageComp 𝒪 g.left f.left).hom ≫
            (inverseImageCongr 𝒪 (congrArg CommaMorphism.left h)).hom))) := by
  subst h
  have hc := D.pullbackComp f g S
  have hAB : ObjectProperty.homMk
        (X := (D.pull (f ≫ g).left).obj S)
        (Y := (D.pull f.left).obj ((D.pull g.left).obj S))
        (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
          (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv) ≫
      ObjectProperty.homMk
        (X := (D.pull f.left).obj ((D.pull g.left).obj S)) (Y := (D.pull (f ≫ g).left).obj S)
        (Functor.whiskerLeft S.obj ((inverseImageComp 𝒪 g.left f.left).hom ≫
          (inverseImageCongr 𝒪 (congrArg CommaMorphism.left (rfl : f ≫ g = f ≫ g))).hom)) =
      𝟙 _ := by
    rw [inverseImageCongr_refl]
    ext n : 3
    simp
    rfl
  have hk : (D.pullbackIso (f ≫ g)).hom.app S =
      ((D.pullbackIso (f ≫ g)).hom.app S ≫
        (D.realize Z).map (ObjectProperty.homMk
          (X := (D.pull (f ≫ g).left).obj S)
          (Y := (D.pull f.left).obj ((D.pull g.left).obj S))
          (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
            (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv))) ≫
        (D.realize Z).map (ObjectProperty.homMk
          (X := (D.pull f.left).obj ((D.pull g.left).obj S)) (Y := (D.pull (f ≫ g).left).obj S)
          (Functor.whiskerLeft S.obj ((inverseImageComp 𝒪 g.left f.left).hom ≫
            (inverseImageCongr 𝒪 (congrArg CommaMorphism.left (rfl : f ≫ g = f ≫ g))).hom))) := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hAB, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  rw [eqToHom_refl, Category.id_comp, hk, hc]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end Coherence

section Pullback

variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω ≠ ℓ)]

variable (ℓ) in
/-- The proper pullback on compactly supported pro-étale cohomology is natural in the
coefficient complex. -/
@[reassoc]
theorem proEtalePullback_naturality {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base)
    [IsProper f.left] {M M' : Realized ℓ X.base.left} (a : M ⟶ M') :
    (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map a ≫ proEtalePullback ℓ f M' =
      proEtalePullback ℓ f M ≫
        (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map ((ordinaryPullback ℓ f).map a) := by
  have h := compactPullback_naturality ℓ f a
  simp only [compactPullback_app] at h
  exact h

end Pullback

section Reduction

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)
variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

set_option maxHeartbeats 600000 in
/-- Cohomology isomorphisms for fixed realization data that are compatible with proper
pullback: the fields `cohomologyIso` and `cohomologyPullback` of `CohomologyComparison`, with
the compatibility stated for the standard derived categories of étale module sheaves and of
`𝒪`-modules. -/
structure CohomologyPullbackComparison (D : RealizationData P (Ω := Ω)) where
  cohomologyIso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :
    etaleCohomology P X.base.left i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i
  cohomologyPullback {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (f : Y.base ⟶ X.base) [IsProper f.left]
    (i : ℕ) :
    letI := HasDerivedCategory.standard (ModuleSheaf X.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleSheaf Y.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleCat.{u} 𝒪)
    CohomologyPullbackCompatible P D f i (cohomologyIso X i) (cohomologyIso Y i)

variable {P}

/-- The coefficient map `σ_γ^* π^* S ⟶ π^* S` of the deck transformation `σ_γ` of a torsor
`π`, on pulled back lisse systems. -/
noncomputable def RealizationData.deckCoefficient (D : RealizationData P (Ω := Ω))
    (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ] (Q : Action X.base.left.Etale Γ)
    [IsFinite Q.V.hom] (γ : Γ) (S : LisseSystems 𝒪 X.base.left) :
    (D.pull (torsorDeck X Q γ).left).obj ((D.pull (torsorProjection X Q).left).obj S) ⟶
      (D.pull (torsorProjection X Q).left).obj S :=
  ObjectProperty.homMk
    (X := (D.pull (torsorDeck X Q γ).left).obj ((D.pull (torsorProjection X Q).left).obj S))
    (Y := (D.pull (torsorProjection X Q).left).obj S)
    (Functor.whiskerLeft S.obj
      ((inverseImageComp 𝒪 (torsorProjection X Q).left (torsorDeck X Q γ).left).hom ≫
        (inverseImageCongr 𝒪
          (congrArg CommaMorphism.left (torsorDeck_comp_torsorProjection X Q γ))).hom))

/-- On compactly supported pro-étale cohomology, the deck pullback of `π^* M` composed with the
identification `σ_γ^* π^* ≅ π^*` agrees, after the pullback isomorphisms of the realization
data, with the deck pullback of the realization of `π^* S` composed with the coefficient map
`RealizationData.deckCoefficient`. -/
theorem RealizationData.torsorDeck_proEtalePullback (D : RealizationData P (Ω := Ω))
    (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ] (Q : Action X.base.left.Etale Γ)
    [IsFinite Q.V.hom] (γ : Γ) (S : LisseSystems 𝒪 X.base.left) :
    (boundedConstructibleLowerShriek ℓ (toPoint (torsorTotal X Q).base)).map
        ((D.pullbackIso (torsorProjection X Q)).inv.app S) ≫
      proEtalePullback ℓ (torsorDeck X Q γ)
          ((ordinaryPullback ℓ (torsorProjection X Q)).obj ((D.realize X).obj S)) ≫
      (boundedConstructibleLowerShriek ℓ (toPoint (torsorTotal X Q).base)).map
        ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ
            (torsorDeck X Q γ) (torsorProjection X Q)).inv.app ((D.realize X).obj S) ≫
          eqToHom (by rw [torsorDeck_comp_torsorProjection]) ≫
          D.pullbackCoefficient (torsorProjection X Q)
            (𝟙 ((D.pull (torsorProjection X Q).left).obj S))) =
    proEtalePullback ℓ (torsorDeck X Q γ)
        ((D.realize (torsorTotal X Q)).obj ((D.pull (torsorProjection X Q).left).obj S)) ≫
      (boundedConstructibleLowerShriek ℓ (toPoint (torsorTotal X Q).base)).map
        (D.pullbackCoefficient (torsorDeck X Q γ) (D.deckCoefficient X Q γ S)) := by
  refine (proEtalePullback_naturality_assoc ℓ (torsorDeck X Q γ)
    (M := (D.realize (torsorTotal X Q)).obj ((D.pull (torsorProjection X Q).left).obj S))
    (M' := (ordinaryPullback ℓ (torsorProjection X Q)).obj ((D.realize X).obj S))
    ((D.pullbackIso (torsorProjection X Q)).inv.app S) _).trans ?_
  rw [← CategoryTheory.Functor.map_comp]
  congr 2
  simp only [RealizationData.pullbackCoefficient, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  exact D.pullbackIso_comp_congr (torsorDeck X Q γ) (torsorProjection X Q)
    (torsorDeck_comp_torsorProjection X Q γ) S

set_option maxHeartbeats 1600000 in
/-- Cohomology isomorphisms compatible with proper pullback are compatible with the trace along
a finite geometric torsor, provided the pro-étale trace followed by the pullback along the torsor
is the sum of the deck pullbacks. -/
theorem CohomologyPullbackComparison.cohomologyTrace_eq {D : RealizationData P (Ω := Ω)}
    (C : CohomologyPullbackComparison P D) (hT : ProEtaleTorsorTracePullback ℓ Ω)
    (X : SeparatedFiniteType Ω) [IsProper X.base.hom] {Γ : Type u} [Group Γ] [Fintype Γ]
    (Q : Action X.base.left.Etale Γ) (hQ : IsFiniteGeometricTorsor X.base.left Q)
    [IsFinite Q.V.hom] [Etale (torsorProjection X Q).left]
    [IsProper (torsorTotal X Q).base.hom] (i : ℕ) (S : LisseSystems 𝒪 X.base.left) :
    (extendedLambdaModules P).map (Functor.whiskerLeft S.obj (inverseImageTrace Q 𝒪 hQ i)) ≫
        (C.cohomologyIso X i).hom.app S =
      (C.cohomologyIso (torsorTotal X Q) i).hom.app
          ((D.pull (torsorProjection X Q).left).obj S) ≫
        (pointGrade ℓ Ω i).map
          ((boundedConstructibleLowerShriek ℓ (toPoint (torsorTotal X Q).base)).map
              ((D.pullbackIso (torsorProjection X Q)).inv.app S) ≫
            proEtaleTrace ℓ (torsorProjection X Q) ((D.realize X).obj S)) := by
  let : HasDerivedCategory (ModuleSheaf X.base.left 𝒪) := HasDerivedCategory.standard _
  let : HasDerivedCategory (ModuleSheaf (torsorTotal X Q).base.left 𝒪) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory (ModuleSheaf Q.V.left 𝒪) := HasDerivedCategory.standard _
  let : HasDerivedCategory (ModuleCat.{u} 𝒪) := HasDerivedCategory.standard _
  have : IsProper (torsorProjection X Q).left := inferInstanceAs (IsProper Q.V.hom)
  let T := (D.pull (torsorProjection X Q).left).obj S
  let M := (D.realize X).obj S
  let N := (D.realize (torsorTotal X Q)).obj T
  let G := pointGrade ℓ Ω i
  let RY := boundedConstructibleLowerShriek ℓ (toPoint (torsorTotal X Q).base)
  let eX := C.cohomologyIso X i
  let eY := C.cohomologyIso (torsorTotal X Q) i
  let HY := cohomology (torsorTotal X Q).base.left 𝒪 i
  let p := (extendedLambdaModules P).map
    (Functor.whiskerLeft S.obj (EtaleDerivedGlobalPullback.cohomologyPullback (torsorProjection X Q).left 𝒪 i) ≫
      Functor.whiskerRight (𝟙 T.obj) HY)
  let t := (extendedLambdaModules P).map
    (Functor.whiskerLeft S.obj (inverseImageTrace Q 𝒪 hQ i))
  let p' := G.map (proEtalePullback ℓ (torsorProjection X Q) M ≫
    RY.map (D.pullbackCoefficient (torsorProjection X Q) (𝟙 T)))
  let t' := G.map (RY.map ((D.pullbackIso (torsorProjection X Q)).inv.app S) ≫
    proEtaleTrace ℓ (torsorProjection X Q) M)
  change t ≫ eX.hom.app S = eY.hom.app T ≫ t'
  -- proper pullback along the torsor projection
  have h1 : p ≫ eY.hom.app T = eX.hom.app S ≫ p' :=
    C.cohomologyPullback (torsorProjection X Q) i S T (𝟙 T)
  -- pullback followed by trace is multiplication by the order of the group
  have hpt : p ≫ t = (Fintype.card Γ) • 𝟙 _ := by
    have key : (Functor.whiskerLeft S.obj
          (EtaleDerivedGlobalPullback.cohomologyPullback (torsorProjection X Q).left 𝒪 i) ≫
        Functor.whiskerRight (𝟙 T.obj) HY) ≫
          Functor.whiskerLeft S.obj (inverseImageTrace Q 𝒪 hQ i) =
        (Fintype.card Γ) • 𝟙 _ := by
      ext n : 2
      have := cohomologyPullback_inverseImageTrace Q 𝒪 hQ i (S.obj.obj n)
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        NatTrans.id_app, CategoryTheory.Functor.map_id, NatTrans.app_nsmul, Category.assoc]
      erw [Category.id_comp]
      exact this
    simp only [p, t, ← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_nsmul,
      CategoryTheory.Functor.map_id]
  -- the comparison of the pullbacks along the torsor projection is a monomorphism
  have hp' : p' = eX.inv.app S ≫ p ≫ eY.hom.app T := by
    rw [h1, Iso.inv_hom_id_app_assoc]
  have hmono : Mono p' := by
    have hc : (Fintype.card Γ : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hid : p' ≫ ((Fintype.card Γ : PadicAlgCl ℓ)⁻¹ • (eY.inv.app T ≫ t ≫ eX.hom.app S)) =
        𝟙 _ := by
      rw [Linear.comp_smul, hp']
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      rw [reassoc_of% hpt, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
        Iso.inv_hom_id_app, ← Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ), smul_smul,
        inv_mul_cancel₀ hc, one_smul]
      rfl
    have : IsSplitMono p' := IsSplitMono.mk' ⟨_, hid⟩
    infer_instance
  rw [← cancel_mono p']
  -- trace followed by pullback along the torsor projection, on the étale side
  have hsum : t ≫ p = ∑ γ : Γ, (extendedLambdaModules P).map
      (Functor.whiskerLeft T.obj
          (EtaleDerivedGlobalPullback.cohomologyPullback (torsorDeck X Q γ).left 𝒪 i) ≫
        Functor.whiskerRight (D.deckCoefficient X Q γ S).hom HY) := by
    simp only [t, p, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_sum]
    congr 1
    ext n : 2
    have := inverseImageTrace_cohomologyPullback Q 𝒪 hQ i (S.obj.obj n)
    simp only [NatTrans.comp_app, NatTrans.app_sum, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, NatTrans.id_app, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    exact this
  -- proper pullback along the deck transformations
  have hd : ∀ γ : Γ, (extendedLambdaModules P).map
        (Functor.whiskerLeft T.obj
            (EtaleDerivedGlobalPullback.cohomologyPullback (torsorDeck X Q γ).left 𝒪 i) ≫
          Functor.whiskerRight (D.deckCoefficient X Q γ S).hom HY) ≫ eY.hom.app T =
      eY.hom.app T ≫ (pointGrade ℓ Ω i).map (proEtalePullback ℓ (torsorDeck X Q γ) N ≫
        RY.map (D.pullbackCoefficient (torsorDeck X Q γ) (D.deckCoefficient X Q γ S))) :=
    fun γ => C.cohomologyPullback (torsorDeck X Q γ) i T T (D.deckCoefficient X Q γ S)
  have hin := hT X Q hQ M
  calc (t ≫ eX.hom.app S) ≫ p' = (t ≫ p) ≫ eY.hom.app T := by
        rw [Category.assoc, ← h1, Category.assoc]
    _ = eY.hom.app T ≫ (pointGrade ℓ Ω i).map (∑ γ : Γ,
          proEtalePullback ℓ (torsorDeck X Q γ) N ≫
            RY.map (D.pullbackCoefficient (torsorDeck X Q γ) (D.deckCoefficient X Q γ S))) := by
        rw [hsum, Preadditive.sum_comp, CategoryTheory.Functor.map_sum, Preadditive.comp_sum]
        exact Finset.sum_congr rfl (fun γ _ => hd γ)
    _ = (eY.hom.app T ≫ t') ≫ p' := by
        rw [Category.assoc]
        congr 1
        simp only [t', p', ← CategoryTheory.Functor.map_comp]
        congr 1
        simp only [Category.assoc]
        rw [reassoc_of% hin]
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        have hγ := D.torsorDeck_proEtalePullback X Q γ S
        simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hγ ⊢
        exact hγ.symm

/-- Compatibility of cohomology isomorphisms with proper pullback does not depend on the chosen
derived categories: it holds for any choice once it holds for the standard ones. -/
theorem cohomologyPullbackCompatible_of_standard {D : RealizationData P (Ω := Ω)}
    {X Y : SeparatedFiniteType Ω} [IsProper X.base.hom] [IsProper Y.base.hom]
    (f : Y.base ⟶ X.base) [IsProper f.left]
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wY} (ModuleSheaf Y.base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] (i : ℕ)
    {eX : etaleCohomology P X.base.left i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i}
    {eY : etaleCohomology P Y.base.left i ≅ D.realize Y ⋙ proEtaleCohomology ℓ Y i}
    (h : letI := HasDerivedCategory.standard (ModuleSheaf X.base.left 𝒪)
      letI := HasDerivedCategory.standard (ModuleSheaf Y.base.left 𝒪)
      letI := HasDerivedCategory.standard (ModuleCat.{u} 𝒪)
      CohomologyPullbackCompatible P D f i eX eY) :
    CohomologyPullbackCompatible P D f i eX eY := by
  intro S T a
  rw [cohomologyPullback_eq_of_hasDerivedCategory f.left 𝒪
    (dY' := HasDerivedCategory.standard (ModuleSheaf X.base.left 𝒪))
    (dZ' := HasDerivedCategory.standard (ModuleSheaf Y.base.left 𝒪))
    (dR' := HasDerivedCategory.standard (ModuleCat.{u} 𝒪))]
  exact h S T a

/-- A cohomology comparison built from cohomology isomorphisms compatible with proper pullback,
given the pro-étale identity `ProEtaleTorsorTracePullback`: compatibility with proper
endomorphisms is the case `X = Y` of compatibility with proper pullback, and compatibility with
the torsor trace is `CohomologyPullbackComparison.cohomologyTrace_eq`. -/
noncomputable def CohomologyPullbackComparison.toCohomologyComparison
    {D : RealizationData P (Ω := Ω)} (C : CohomologyPullbackComparison P D)
    (hT : ProEtaleTorsorTracePullback ℓ Ω) : CohomologyComparison.{u, wX, wY, wR} P D where
  cohomologyIso := C.cohomologyIso
  cohomologyPullback := by
    intro X Y _ _ f _ _ _ _ i
    exact cohomologyPullbackCompatible_of_standard f i (C.cohomologyPullback f i)
  cohomologyEndomorphism := by
    intro X _ f _ _ _ i
    exact cohomologyPullbackCompatible_of_standard f i (C.cohomologyPullback f i)
  cohomologyTrace := by
    intro X _ Γ _ _ Q hQ _ _ _ i S
    have : IsFinite Q.V.hom := hQ.2.1
    have : Etale (torsorProjection X Q).left := Q.V.prop
    have : IsProper (torsorTotal X Q).base.hom :=
      inferInstanceAs (IsProper (Q.V.hom ≫ X.base.hom))
    exact C.cohomologyTrace_eq hT X Q hQ i S

variable (P Ω) in
/-- Realization data whose pullback isomorphisms are the canonical comparisons admit cohomology
isomorphisms compatible with proper pullback. -/
def CanonicalCohomologyPullbackComparison : Prop :=
  ∀ D : RealizationData P (Ω := Ω), D.HasCanonicalPullback →
    Nonempty (CohomologyPullbackComparison P D)

end Reduction

/-- `CanonicalCohomologyPullbackComparison` in the setting of `CoherentComparisonStatement`. -/
def CanonicalCohomologyPullbackComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ∀ (hℓ : ringChar k ≠ ℓ),
  ∀ (P : CoefficientPresentation ℓ 𝒪 K),
    letI : Fact (ringChar Ω).Prime :=
      ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
    letI : Fact (ringChar Ω ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
    CanonicalCohomologyPullbackComparison P Ω

/-- The torsor trace reduction: cohomology isomorphisms compatible with proper pullback,
together with the pro-étale identity `ProEtaleTorsorTracePullbackStatement`, give the
cohomology comparison `CanonicalCohomologyComparisonStatement`. -/
def CohomologyComparisonTraceReductionStatement : Prop :=
  CanonicalCohomologyPullbackComparisonStatement.{u} →
    ProEtaleTorsorTracePullbackStatement.{u} →
      CanonicalCohomologyComparisonStatement.{u, wX, wY, wR}

theorem cohomologyComparisonTraceReduction :
    CohomologyComparisonTraceReductionStatement.{u, wX, wY, wR} := by
  intro hC hT k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓO hℓ P
  have : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  intro D hD
  obtain ⟨C⟩ := hC k Ω 𝒪 K ℓ hℓO hℓ P D hD
  exact ⟨C.toCohomologyComparison (hT ℓ Ω)⟩

end Langlands.Geometry.LambdaAdicRealization
