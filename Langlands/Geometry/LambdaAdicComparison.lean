import Langlands.Geometry.LambdaAdicRealization
import Langlands.Geometry.ProEtaleGaloisTrace
import Langlands.Geometry.ProEtaleTorsorGaloisAction
import WeilConjectures.TraceFormula.PointTrace

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)

/-- Apply a functor of levels to a lisse system and take the scalar-extended λ-adic limit. -/
noncomputable def lambdaOfLevels {X : Scheme.{u}} (F : ModuleSheaf X 𝒪 ⥤ ModuleCat.{u} 𝒪) :
    LisseSystems 𝒪 X ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X)) ⋙
    (Functor.whiskeringRight _ _ _).obj F ⋙ extendedLambdaModules P

/-- The levelwise étale cohomology tower, localized at `K` and then extended to `ℚ̄_ℓ`. -/
noncomputable def etaleCohomology (X : Scheme.{u}) (i : ℕ) :
    LisseSystems 𝒪 X ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  lambdaOfLevels P (cohomology X 𝒪 i)

/-- The scalar-extended stalk limit. Sections on the separably closed point after inverse image
are the geometric stalk, in the form used by `localOperator`. -/
noncomputable def etaleStalk {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) : LisseSystems 𝒪 X ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  lambdaOfLevels P (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω)) 𝒪)

/-- Cohomological degree `i` on the package point. The shift of the source unit is `-i`. -/
noncomputable def pointGrade (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type u) [Field Ω]
    [Fact (ringChar Ω ≠ ℓ)] (i : ℤ) :
    Realized ℓ (Spec (.of Ω)) ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  (ProEtale.boundedConstructible (rationalRing ℓ (Spec (.of Ω)))).ι ⋙ gradedHom ℓ Ω (-i)

section Geometry

variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable (ℓ) in
/-- Compactly supported pro-étale cohomology in cohomological degree `i`. -/
noncomputable def proEtaleCohomology (X : SeparatedFiniteType Ω) (i : ℤ) :
    Realized ℓ X.base.left ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  boundedConstructibleLowerShriek ℓ (toPoint X.base) ⋙ pointGrade ℓ Ω i

variable (ℓ) in
/-- Ordinary derived pullback of a bounded constructible realization. -/
noncomputable abbrev ordinaryPullback {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base) :=
  boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f

variable (ℓ) in
/-- The proper pullback on compactly supported cohomology uses the unit of ordinary pullback
and pushforward, the proper comparison, and the composition map for compact supports. -/
noncomputable def proEtalePullback {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base)
    [IsProper f.left] (M : Realized ℓ X.base.left) :
    (boundedConstructibleLowerShriek ℓ (toPoint X.base)).obj M ⟶
      (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).obj ((ordinaryPullback ℓ f).obj M) :=
  (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
      ((boundedConstructibleUpperStarLowerStarAdjunction ℓ f).unit.app M) ≫
    (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
      ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).inv.app _) ≫
    (boundedConstructibleLowerShriekCompToPoint ℓ f).hom.app _

end Geometry

-- Use the localization of the package's ordinary derived pullback at a geometric point.
noncomputable local instance (priority := 30000) stalkDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable (ℓ) in
/-- The cohomology of the ordinary derived stalk at a geometric point. -/
noncomputable def proEtaleStalk {X : Scheme.{u}} {Ω' : Type u} [Field Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X) (i : ℤ) :
    Realized ℓ X ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  (ProEtale.boundedConstructible (rationalRing ℓ X)).ι ⋙
    (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor ⋙ gradedHom ℓ Ω' (-i)

/-- The Library's composition isomorphism on stalk limits, before and after the inverse image. -/
noncomputable def etaleStalkComp {X Y : Scheme.{u}} {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (x : Spec (.of Ω') ⟶ Y) (f : Y ⟶ X) (S : LisseSystems 𝒪 X)
    (h : ∀ T : LisseSystems 𝒪 X, IsLisseReductionSystem (T.obj ⋙ inverseImage f 𝒪)) :
    (etaleStalk P (x ≫ f)).obj S ≅ (etaleStalk P x).obj ((systemPullback f h).obj S) :=
  (extendedLambdaModules P).mapIso (Functor.isoWhiskerLeft S.obj
    (Functor.isoWhiskerRight (inverseImageComp 𝒪 f x).symm (sections (Spec (.of Ω')) 𝒪)))

section Geometry

variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable (ℓ) in
/-- Composition of derived pullbacks gives the corresponding identification of derived stalks. -/
noncomputable def proEtaleStalkComp {X Y : SeparatedFiniteType Ω} {Ω' : Type u} [Field Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ Y.base.left) (f : Y.base ⟶ X.base)
    (M : Realized ℓ X.base.left) (i : ℤ) :
    (proEtaleStalk ℓ (x ≫ f.left) i).obj M ≅
      (proEtaleStalk ℓ x i).obj ((ordinaryPullback ℓ f).obj M) :=
  (gradedHom ℓ Ω' (-i)).mapIso
    ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) x f.left).app M.obj ≪≫
      (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.mapIso
        ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ f).symm.app M))

/-- Bounded constructibility and coherent pullback for the specified adic realization.
The finite-level test is the adjunction unit for the change of sites. -/
structure RealizationData where
  preservesLisse {X Y : Scheme.{u}} (f : X ⟶ Y) (S : LisseSystems 𝒪 Y) :
    IsLisseReductionSystem (S.obj ⋙ inverseImage f 𝒪)
  finiteLevel (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left) (n : ℕᵒᵖ) :
    IsIso ((levelUnit P X.base.left).app (S.obj.obj n))
  bounded (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left) :
    ProEtale.boundedConstructible (rationalRing ℓ X.base.left)
      ((ambientRealization P X.base.left).obj S.obj)
  pullbackIso {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base) :
    realizationFunctor P X.base.left (bounded X) ⋙ ordinaryPullback ℓ f ≅
      systemPullback f.left (preservesLisse f.left) ⋙ realizationFunctor P Y.base.left (bounded Y)
  pullbackId (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left) :
    (pullbackIso (𝟙 X.base)).hom.app S ≫
      (realizationFunctor P X.base.left (bounded X)).map
        (ObjectProperty.homMk (Functor.whiskerLeft S.obj (inverseImageId 𝒪 X.base.left).hom)) =
    (boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ X.base).hom.app
      ((realizationFunctor P X.base.left (bounded X)).obj S)
  pullbackComp {X Y Z : SeparatedFiniteType Ω} (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base)
      (S : LisseSystems 𝒪 X.base.left) :
    (pullbackIso (f ≫ g)).hom.app S ≫
      (realizationFunctor P Z.base.left (bounded Z)).map
        (ObjectProperty.homMk
          (Y := (systemPullback f.left (preservesLisse f.left)).obj
            ((systemPullback g.left (preservesLisse g.left)).obj S))
          (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
            (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv)) =
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).hom.app
        ((realizationFunctor P X.base.left (bounded X)).obj S) ≫
      (ordinaryPullback ℓ f).map ((pullbackIso g).hom.app S) ≫
      (pullbackIso f).hom.app ((systemPullback g.left (preservesLisse g.left)).obj S)

variable {P} in
/-- The realization functor with the bounded constructibility property supplied by the comparison. -/
noncomputable abbrev RealizationData.realize (D : RealizationData P (Ω := Ω))
    (X : SeparatedFiniteType Ω) :=
  realizationFunctor P X.base.left (D.bounded X)

variable {P} in
/-- The pullback of a system along a scheme morphism, including a geometric base change. -/
noncomputable abbrev RealizationData.pull (D : RealizationData P (Ω := Ω))
    {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  systemPullback f (D.preservesLisse f)

variable {P} in
/-- A coefficient map into a system pulled back on the geometric scheme, expressed on realizations. -/
noncomputable def RealizationData.pullbackCoefficient (D : RealizationData P (Ω := Ω))
    {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base)
    {S : LisseSystems 𝒪 X.base.left} {T : LisseSystems 𝒪 Y.base.left}
    (a : (D.pull f.left).obj S ⟶ T) :
    (ordinaryPullback ℓ f).obj ((D.realize X).obj S) ⟶ (D.realize Y).obj T :=
  (D.pullbackIso f).hom.app S ≫ (D.realize Y).map a

variable {P} in
/-- A map between two pullbacks, transported to ordinary pullbacks on the pro-étale side. -/
noncomputable def RealizationData.pullbackMap (D : RealizationData P (Ω := Ω))
    {X Y Z : SeparatedFiniteType Ω} (f : Z.base ⟶ X.base) (g : Z.base ⟶ Y.base)
    {S : LisseSystems 𝒪 X.base.left} {T : LisseSystems 𝒪 Y.base.left}
    (v : (D.pull f.left).obj S ⟶ (D.pull g.left).obj T) :
    (ordinaryPullback ℓ f).obj ((D.realize X).obj S) ⟶
      (ordinaryPullback ℓ g).obj ((D.realize Y).obj T) :=
  D.pullbackCoefficient f v ≫ (D.pullbackIso g).inv.app T

/-- The total scheme of the torsor, with its separated finite-type structure over the field. -/
noncomputable abbrev torsorTotal (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] : SeparatedFiniteType Ω where
  base := Over.mk (Q.V.hom ≫ X.base.hom)
  locallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType (Q.V.hom ≫ X.base.hom))
  quasiCompact := inferInstanceAs (QuasiCompact (Q.V.hom ≫ X.base.hom))
  isSeparated := inferInstanceAs (IsSeparated (Q.V.hom ≫ X.base.hom))

/-- The torsor projection over the geometric field. -/
noncomputable abbrev torsorProjection (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] : (torsorTotal X Q).base ⟶ X.base :=
  Over.homMk Q.V.hom

variable (ℓ) in
/-- The compactly supported trace for a finite geometric torsor is the Galois covering
trace for the action by inverse deck transformations. -/
noncomputable def proEtaleTrace (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ] [Fintype Γ]
    (Q : Action X.base.left.Etale Γ) (hQ : IsFiniteGeometricTorsor X.base.left Q)
    (M : Realized ℓ X.base.left) :
    letI : IsFinite Q.V.hom := hQ.2.1
    let Y := torsorTotal X Q
    letI : LocallyOfFiniteType Y.base.hom := Y.locallyOfFiniteType
    letI : QuasiCompact Y.base.hom := Y.quasiCompact
    letI : IsSeparated Y.base.hom := Y.isSeparated
    (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).obj
      ((ordinaryPullback ℓ (torsorProjection X Q)).obj M) ⟶
      (boundedConstructibleLowerShriek ℓ (toPoint X.base)).obj M :=
  letI : IsFinite Q.V.hom := hQ.2.1
  letI : IsFinite (torsorProjection X Q).left := hQ.2.1
  letI : Etale (torsorProjection X Q).left := Q.V.prop
  letI : LocallyOfFiniteType (torsorTotal X Q).base.hom := (torsorTotal X Q).locallyOfFiniteType
  letI : QuasiCompact (torsorTotal X Q).base.hom := (torsorTotal X Q).quasiCompact
  letI : IsSeparated (torsorTotal X Q).base.hom := (torsorTotal X Q).isSeparated
  letI : Surjective (torsorProjection X Q).left := ⟨hQ.2.2.1⟩
  proEtaleGaloisTrace ℓ (torsorProjection X Q) (deck_inv_comp Q) (deck_inv_comp_deck_inv Q)
    (isGaloisAction_deck_inv Q hQ) M

/-- The square for proper pullback followed by an actual map of coefficient systems. -/
def CohomologyPullbackCompatible (D : RealizationData P (Ω := Ω)) {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (f : Y.base ⟶ X.base) [IsProper f.left]
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wY} (ModuleSheaf Y.base.left 𝒪)] [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (i : ℕ) (eX : etaleCohomology P X.base.left i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i)
    (eY : etaleCohomology P Y.base.left i ≅ D.realize Y ⋙ proEtaleCohomology ℓ Y i) : Prop :=
  ∀ (S : LisseSystems 𝒪 X.base.left) (T : LisseSystems 𝒪 Y.base.left)
    (a : (D.pull f.left).obj S ⟶ T),
    (extendedLambdaModules P).map
        (Functor.whiskerLeft S.obj (cohomologyPullback f.left 𝒪 i) ≫
          Functor.whiskerRight a.hom (cohomology Y.base.left 𝒪 i)) ≫ eY.hom.app T =
      eX.hom.app S ≫
        (pointGrade ℓ Ω i).map
          (proEtalePullback ℓ f ((D.realize X).obj S) ≫
            (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map
              (D.pullbackCoefficient f a))

set_option maxHeartbeats 600000 in
/-- Existence data for the comparison, with squares for the actual cohomological and stalk maps. -/
structure ComparisonData where
  realization : RealizationData P (Ω := Ω)
  cohomologyIso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :
    etaleCohomology P X.base.left i ≅ realization.realize X ⋙ proEtaleCohomology ℓ X i
  cohomologyNegative (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (S : LisseSystems 𝒪 X.base.left) (i : ℤ) (hi : i < 0) :
    IsZero ((proEtaleCohomology ℓ X i).obj ((realization.realize X).obj S))
  finiteDimensional (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (S : LisseSystems 𝒪 X.base.left) (i : ℕ) :
    FiniteDimensional K (lambdaSpace K (S.obj ⋙ cohomology X.base.left 𝒪 i))
  eventuallyZero (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (S : LisseSystems 𝒪 X.base.left) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → Subsingleton (lambdaSpace K (S.obj ⋙ cohomology X.base.left 𝒪 i))
  cohomologyPullback {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (f : Y.base ⟶ X.base) [IsProper f.left]
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wY} (ModuleSheaf Y.base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] (i : ℕ) :
    CohomologyPullbackCompatible P realization f i (cohomologyIso X i) (cohomologyIso Y i)
  cohomologyEndomorphism (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (f : X.base ⟶ X.base) [IsProper f.left]
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] (i : ℕ) :
    CohomologyPullbackCompatible P realization f i (cohomologyIso X i) (cohomologyIso X i)
  cohomologyTrace (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    {Γ : Type u} [Group Γ] [Fintype Γ] (Q : Action X.base.left.Etale Γ)
    (hQ : IsFiniteGeometricTorsor X.base.left Q)
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wY} (ModuleSheaf Q.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (i : ℕ) (S : LisseSystems 𝒪 X.base.left) :
    letI : IsFinite Q.V.hom := hQ.2.1
    let Y := torsorTotal X Q
    let f := torsorProjection X Q
    letI : IsProper Y.base.hom :=
      inferInstanceAs (IsProper (Q.V.hom ≫ X.base.hom))
    (extendedLambdaModules P).map (Functor.whiskerLeft S.obj (inverseImageTrace Q 𝒪 hQ i)) ≫
        (cohomologyIso X i).hom.app S =
      (cohomologyIso Y i).hom.app ((realization.pull f.left).obj S) ≫
        (pointGrade ℓ Ω i).map
          ((boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map
              ((realization.pullbackIso f).inv.app S) ≫
            proEtaleTrace ℓ X Q hQ ((realization.realize X).obj S))
  stalkIso (X : SeparatedFiniteType Ω) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X.base.left) :
    etaleStalk P x ≅ realization.realize X ⋙ proEtaleStalk ℓ x 0
  stalkOffZero (X : SeparatedFiniteType Ω) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X.base.left) (i : ℤ) (hi : i ≠ 0)
    (S : LisseSystems 𝒪 X.base.left) :
    IsZero ((proEtaleStalk ℓ x i).obj ((realization.realize X).obj S))
  stalkPullback {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)]
    (x : Spec (.of Ω') ⟶ Y.base.left) (S : LisseSystems 𝒪 X.base.left) :
    (etaleStalkComp P x f.left S (realization.preservesLisse f.left)).hom ≫
        (stalkIso Y x).hom.app ((realization.pull f.left).obj S) =
      (stalkIso X (x ≫ f.left)).hom.app S ≫
        (proEtaleStalkComp ℓ x f ((realization.realize X).obj S) 0).hom ≫
        (proEtaleStalk ℓ x 0).map ((realization.pullbackIso f).hom.app S)

end Geometry

/-- Comparison for lisse systems over an algebraic closure of a finite field, with complete
discrete valuation coefficients and compatible integral and rational scalar identifications. -/
def LambdaAdicComparisonStatement : Prop :=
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
    Nonempty (ComparisonData.{u, wX, wY, wR} P (Ω := Ω))

end Langlands.Geometry.LambdaAdicRealization
