import Langlands.Geometry.LambdaAdicCohomologyTraceReduction

/-!
# Reducing the proper pullback comparison to pushforward cohomology

`CanonicalCohomologyPullbackComparison` asks, for realization data with canonical pullbacks, for
isomorphisms between λ-adic étale cohomology and compactly supported pro-étale cohomology of
the realization, compatible with proper pullback. On a proper scheme both sides are compared
with the cohomology of the derived pushforward to the point, `pushforwardCohomology`, whose
proper pullback `pushforwardPullback` is built from the unit of `Lg^* ⊣ Rg_*` and the
composition isomorphism of derived pushforwards.

* `ProperPushforwardComparison` (a statement about the package's six functors): on a proper
  scheme, compactly supported cohomology of bounded constructible complexes is the
  cohomology of the derived pushforward, compatibly with proper pullback.
* `ProperLambdaAdicComparison` (the λ-adic comparison): on a proper scheme, λ-adic étale
  cohomology of a lisse system is the cohomology of the derived pushforward of its ambient
  realization, compatibly with proper pullback and the canonical pullback comparison
  `ambientPullbackMap`.

`CohomologyPullbackReductionStatement` says that the two statements imply
`CanonicalCohomologyPullbackComparisonStatement`, and `cohomologyPullbackReduction` proves it.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

-- The same small-hom localization as in `LambdaAdicRealization`.
noncomputable local instance (priority := 30000) cohomologyPullbackReductionDerived
    {X : Scheme.{u}} (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Pushforward

variable (ℓ : ℕ) [Fact ℓ.Prime] {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)]

/-- The cohomology `Hⁱ(X, K) = Hom(𝟙[-i], Ra_* K)` in degree `i` of a complex of `ℚ̄_ℓ`-module
objects on the pro-étale site of `X`, through the derived pushforward along the structure
morphism `a : X ⟶ Spec Ω`. -/
noncomputable def pushforwardCohomology (X : SeparatedFiniteType Ω) (i : ℤ) :
    DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (rationalRing ℓ X.base.left)) ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  (lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).rightDerivedFunctor ⋙
    gradedHom ℓ Ω (-i)

variable {ℓ}

omit [Fact (ringChar Ω).Prime] in
/-- The structure morphism of `Y` factors through `g` and the structure morphism of `X`. -/
theorem left_comp_toPoint_left {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base) :
    g.left ≫ (toPoint X.base).left = (toPoint Y.base).left := by
  rw [← Over.comp_left, comp_toPoint]

/-- The pullback along `g : Y ⟶ X` on derived pushforwards to the point, for a map
`a : Lg^* K ⟶ K'`: the unit `K ⟶ Rg_* Lg^* K` of `Lg^* ⊣ Rg_*`, then `Rg_* a`, pushed to the
point, followed by the composition isomorphism `Ra_{X,*} Rg_* ≅ Ra_{Y,*}`. -/
noncomputable def derivedPushforwardPullback {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (rationalRing ℓ X.base.left))}
    {K' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (rationalRing ℓ Y.base.left))}
    (a : (upperStar (Profinite.padicAlgClRingObj ℓ) g.left).leftDerivedFunctor.obj K ⟶ K') :
    (lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).rightDerivedFunctor.obj K ⟶
      (lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint Y.base).left).rightDerivedFunctor.obj K' :=
  (lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).rightDerivedFunctor.map
      ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g.left).unit.app K ≫
        (lowerStar (Profinite.padicAlgClRingObj ℓ) g.left).rightDerivedFunctor.map a) ≫
    (rightDerivedLowerStarComp (Profinite.padicAlgClRingObj ℓ) g.left
      (toPoint X.base).left).hom.app K' ≫
    (eqToIso (congrArg (fun h ↦ (lowerStar (Profinite.padicAlgClRingObj ℓ) h).rightDerivedFunctor)
      (left_comp_toPoint_left g))).hom.app K'

/-- The pullback `Hⁱ(X, K) ⟶ Hⁱ(Y, K')` along `g : Y ⟶ X` induced by `a : Lg^* K ⟶ K'`. -/
noncomputable def pushforwardPullback {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (rationalRing ℓ X.base.left))}
    {K' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (rationalRing ℓ Y.base.left))}
    (a : (upperStar (Profinite.padicAlgClRingObj ℓ) g.left).leftDerivedFunctor.obj K ⟶ K')
    (i : ℤ) :
    (pushforwardCohomology ℓ X i).obj K ⟶ (pushforwardCohomology ℓ Y i).obj K' :=
  (gradedHom ℓ Ω (-i)).map (derivedPushforwardPullback g a)

omit [Fact (ringChar Ω).Prime] in
/-- The pullback is natural in the target complex. -/
theorem pushforwardPullback_comp {X Y : SeparatedFiniteType Ω} (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (rationalRing ℓ X.base.left))}
    {K' K'' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (rationalRing ℓ Y.base.left))}
    (a : (upperStar (Profinite.padicAlgClRingObj ℓ) g.left).leftDerivedFunctor.obj K ⟶ K')
    (b : K' ⟶ K'') (i : ℤ) :
    pushforwardPullback g a i ≫ (pushforwardCohomology ℓ Y i).map b =
      pushforwardPullback g (a ≫ b) i := by
  simp only [pushforwardPullback, pushforwardCohomology, Functor.comp_map, ← Functor.map_comp]
  congr 1
  simp only [derivedPushforwardPullback, Category.assoc, Functor.map_comp]
  congr 2
  rw [← NatTrans.naturality, ← NatTrans.naturality_assoc]
  rfl

end Pushforward

section Statements

variable (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type u) [Field Ω] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)]

/-- On proper schemes, compactly supported pro-étale cohomology of bounded constructible
complexes is the cohomology of the derived pushforward to the point, and proper pullback
`proEtalePullback` corresponds to `pushforwardPullback` of the identification
`ι (Lg^* M) = Lg^* (ι M)`. -/
structure ProperPushforwardComparison where
  iso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℤ) :
    proEtaleCohomology ℓ X i ≅
      (ProEtale.boundedConstructible (rationalRing ℓ X.base.left)).ι ⋙
        pushforwardCohomology ℓ X i
  pullback {X Y : SeparatedFiniteType Ω} [IsProper X.base.hom] [IsProper Y.base.hom]
    (g : Y.base ⟶ X.base) [IsProper g.left] (i : ℤ) (M : Realized ℓ X.base.left) :
    (iso X i).hom.app M ≫
        pushforwardPullback g
          ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ g).inv.app
            M) i =
      (pointGrade ℓ Ω i).map (proEtalePullback ℓ g M) ≫
        (iso Y i).hom.app ((ordinaryPullback ℓ g).obj M)

end Statements

section Statements

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)
variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable (Ω) in
set_option maxHeartbeats 600000 in
/-- On proper schemes, the λ-adic étale cohomology of a lisse system is the cohomology of the
derived pushforward of its ambient realization, and étale proper pullback followed by a map
of systems corresponds to `pushforwardPullback` of the canonical pullback comparison
`ambientPullbackMap` followed by the realization of the map. The étale compatibility is
stated for the standard derived categories of étale module sheaves and of `𝒪`-modules. -/
structure ProperLambdaAdicComparison (hL : PreservesLisse 𝒪) where
  iso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :
    etaleCohomology P X.base.left i ≅
      ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        ambientRealization P X.base.left ⋙ pushforwardCohomology ℓ X i
  pullback {X Y : SeparatedFiniteType Ω} [IsProper X.base.hom] [IsProper Y.base.hom]
    (g : Y.base ⟶ X.base) [IsProper g.left] (i : ℕ) :
    letI := HasDerivedCategory.standard (ModuleSheaf X.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleSheaf Y.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleCat.{u} 𝒪)
    ∀ (S : LisseSystems 𝒪 X.base.left) (T : LisseSystems 𝒪 Y.base.left)
      (b : (systemPullback g.left (hL g.left)).obj S ⟶ T),
      (extendedLambdaModules P).map
          (Functor.whiskerLeft S.obj (cohomologyPullback g.left 𝒪 i) ≫
            Functor.whiskerRight b.hom (cohomology Y.base.left 𝒪 i)) ≫ (iso Y i).hom.app T =
        (iso X i).hom.app S ≫
          pushforwardPullback g
            ((ambientPullbackMap P g.left).app S.obj ≫
              (ambientRealization P Y.base.left).map b.hom) i

end Statements

/-- `ProperPushforwardComparison` over an algebraic closure of a finite field. -/
def ProperPushforwardComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ringChar k ≠ ℓ),
    letI : Fact (ringChar Ω).Prime :=
      ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
    letI : Fact (ringChar Ω ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
    Nonempty (ProperPushforwardComparison ℓ Ω)

/-- `ProperLambdaAdicComparison` in the setting of `CoherentComparisonStatement`, for every
choice of the lisse inverse images, when the levelwise units are isomorphisms. -/
def ProperLambdaAdicComparisonStatement : Prop :=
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
    ∀ hL : PreservesLisse 𝒪, LevelUnitsIso P Ω → Nonempty (ProperLambdaAdicComparison P Ω hL)

section Reduction

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] {P : CoefficientPresentation ℓ 𝒪 K}
variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The cohomology isomorphisms of realization data obtained from the two comparisons with
pushforward cohomology. -/
noncomputable def cohomologyIsoOfPushforward (c : ProperPushforwardComparison ℓ Ω)
    (D : RealizationData P (Ω := Ω)) (e : ProperLambdaAdicComparison P Ω D.preservesLisse)
    (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :
    etaleCohomology P X.base.left i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i :=
  e.iso X i ≪≫ (Functor.isoWhiskerLeft (D.realize X) (c.iso X i)).symm

set_option maxHeartbeats 1600000 in
/-- The cohomology isomorphisms `cohomologyIsoOfPushforward` are compatible with proper
pullback. -/
theorem cohomologyPullbackCompatible_of_pushforward (c : ProperPushforwardComparison ℓ Ω)
    (D : RealizationData P (Ω := Ω)) (hD : D.HasCanonicalPullback)
    (e : ProperLambdaAdicComparison P Ω D.preservesLisse)
    {X Y : SeparatedFiniteType Ω} [IsProper X.base.hom] [IsProper Y.base.hom]
    (g : Y.base ⟶ X.base) [IsProper g.left] (i : ℕ) :
    letI := HasDerivedCategory.standard (ModuleSheaf X.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleSheaf Y.base.left 𝒪)
    letI := HasDerivedCategory.standard (ModuleCat.{u} 𝒪)
    CohomologyPullbackCompatible P D g i (cohomologyIsoOfPushforward c D e X i)
      (cohomologyIsoOfPushforward c D e Y i) := by
  intro S T a
  have hc := c.pullback g (i : ℤ) ((D.realize X).obj S)
  have hn : (pointGrade ℓ Ω i).map ((boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map
        (D.pullbackCoefficient g a)) ≫ (c.iso Y i).hom.app ((D.realize Y).obj T) =
      (c.iso Y i).hom.app ((ordinaryPullback ℓ g).obj ((D.realize X).obj S)) ≫
        (pushforwardCohomology ℓ Y i).map
          ((ProEtale.boundedConstructible (rationalRing ℓ Y.base.left)).ι.map
            (D.pullbackCoefficient g a)) :=
    (c.iso Y i).hom.naturality (D.pullbackCoefficient g a)
  have he := e.pullback g i S T a
  have hφ : (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ g).inv.app
        ((D.realize X).obj S) ≫
      (ProEtale.boundedConstructible (rationalRing ℓ Y.base.left)).ι.map
        (D.pullbackCoefficient g a) =
      (ambientPullbackMap P g.left).app S.obj ≫ (ambientRealization P Y.base.left).map a.hom := by
    have h1 : (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ g).inv.app
        ((D.realize X).obj S) = 𝟙 _ := rfl
    rw [h1, Category.id_comp, RealizationData.pullbackCoefficient, hD g, Functor.map_comp]
    rfl
  simp only [cohomologyIsoOfPushforward, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Category.assoc]
  rw [reassoc_of% he]
  congr 1
  rw [← Iso.app_inv, ← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    Iso.app_hom, Iso.app_hom]
  change _ = (pointGrade ℓ Ω i).map (proEtalePullback ℓ g ((D.realize X).obj S) ≫
      (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map (D.pullbackCoefficient g a)) ≫ _
  rw [Functor.map_comp, Category.assoc, hn, reassoc_of% hc.symm, pushforwardPullback_comp, hφ]

/-- Realization data with canonical pullbacks have cohomology isomorphisms compatible with
proper pullback, given the two comparisons with pushforward cohomology. -/
noncomputable def CohomologyPullbackComparison.ofPushforward (c : ProperPushforwardComparison ℓ Ω)
    (D : RealizationData P (Ω := Ω)) (hD : D.HasCanonicalPullback)
    (e : ProperLambdaAdicComparison P Ω D.preservesLisse) : CohomologyPullbackComparison P D where
  cohomologyIso X _ i := cohomologyIsoOfPushforward c D e X i
  cohomologyPullback g _ i := cohomologyPullbackCompatible_of_pushforward c D hD e g i

end Reduction

/-- The reduction of `CanonicalCohomologyPullbackComparisonStatement` to the comparison of
compactly supported cohomology with pushforward cohomology on proper schemes and the λ-adic
comparison of pushforward cohomology with étale cohomology. -/
def CohomologyPullbackReductionStatement : Prop :=
  ProperPushforwardComparisonStatement.{u} → ProperLambdaAdicComparisonStatement.{u} →
    CanonicalCohomologyPullbackComparisonStatement.{u}

theorem cohomologyPullbackReduction : CohomologyPullbackReductionStatement.{u} := by
  intro hc he k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓO hℓ P
  have : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  intro D hD
  obtain ⟨c⟩ := hc k Ω ℓ hℓ
  obtain ⟨e⟩ := he k Ω 𝒪 K ℓ hℓO hℓ P D.preservesLisse D.finiteLevel
  exact ⟨CohomologyPullbackComparison.ofPushforward c D hD e⟩

end Langlands.Geometry.LambdaAdicRealization
