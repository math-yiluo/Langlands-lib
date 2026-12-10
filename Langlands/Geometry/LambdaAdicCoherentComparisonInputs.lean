import Langlands.Geometry.LambdaAdicRealizationPullback

/-!
# Inputs for the coherent realization data

`CoherentComparison` asks for realization data with coherent pullback isomorphisms, together
with cohomology and stalk comparisons. This module states inputs about the canonical pullback
comparison `realizationPullbackMap`: that it is an isomorphism, that it satisfies the identity
and composition coherences, and that realization data whose pullback isomorphisms are the
canonical comparisons admit the cohomology comparison and the stalk comparison.
`CoherentComparisonReductionStatement` says that these inputs imply
`CoherentComparisonStatement`.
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

-- The same small-hom localization as in `LambdaAdicComparison`.
noncomputable local instance (priority := 30000) coherentInputDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Setting

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)

variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable (Ω) in
/-- Under the hypotheses of `CoherentComparison`, the canonical pullback comparison
`f^* (ℚ̄_ℓ ⊗ᴸ lim_n F_n) ⟶ ℚ̄_ℓ ⊗ᴸ lim_n f^* F_n` is an isomorphism for every lisse system on a
separated finite-type scheme and every morphism of such schemes. -/
def CanonicalPullbackIsIso : Prop :=
  PreservesLisse 𝒪 → LevelUnitsIso P Ω → AmbientBounded P Ω →
    ∀ {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base) (S : LisseSystems 𝒪 X.base.left),
      IsIso ((ambientPullbackMap P f.left).app S.obj)

variable (Ω) in
/-- Under the hypotheses of `CoherentComparison`, the canonical pullback comparisons of the
realizations satisfy the identity and composition coherences of `RealizationData`. -/
def CanonicalPullbackCoherent : Prop :=
  ∀ (hL : PreservesLisse 𝒪), LevelUnitsIso P Ω → ∀ (hB : AmbientBounded P Ω),
    (∀ (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left),
      (realizationPullbackMap (𝟙 X.base) (hB X) (hB X) (hL (CommaMorphism.left (𝟙 X.base)))).app S ≫
        (realizationFunctor P X.base.left (hB X)).map
          (ObjectProperty.homMk (Functor.whiskerLeft S.obj (inverseImageId 𝒪 X.base.left).hom)) =
      (boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ X.base).hom.app
        ((realizationFunctor P X.base.left (hB X)).obj S)) ∧
    ∀ {X Y Z : SeparatedFiniteType Ω} (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base)
      (S : LisseSystems 𝒪 X.base.left),
      (realizationPullbackMap (f ≫ g) (hB X) (hB Z) (hL (CommaMorphism.left (f ≫ g)))).app S ≫
        (realizationFunctor P Z.base.left (hB Z)).map
          (ObjectProperty.homMk
            (Y := (systemPullback f.left (hL f.left)).obj
              ((systemPullback g.left (hL g.left)).obj S))
            (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
              (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv)) =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).hom.app
          ((realizationFunctor P X.base.left (hB X)).obj S) ≫
        (ordinaryPullback ℓ f).map
          ((realizationPullbackMap g (hB X) (hB Y) (hL g.left)).app S) ≫
        (realizationPullbackMap f (hB Y) (hB Z) (hL f.left)).app
          ((systemPullback g.left (hL g.left)).obj S)

variable {P} in
/-- The pullback isomorphisms of the realization data `D` are the canonical comparisons
`realizationPullbackMap`. -/
def RealizationData.HasCanonicalPullback (D : RealizationData P (Ω := Ω)) : Prop :=
  ∀ {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base),
    (D.pullbackIso f).hom =
      realizationPullbackMap f (D.bounded X) (D.bounded Y) (D.preservesLisse f.left)

set_option maxHeartbeats 600000 in
/-- The cohomology comparison for fixed realization data: the cohomology fields of
`CohomologyStalkComparison`. -/
structure CohomologyComparison (D : RealizationData P (Ω := Ω)) where
  cohomologyIso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :
    etaleCohomology P X.base.left i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i
  cohomologyPullback {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (f : Y.base ⟶ X.base) [IsProper f.left]
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wY} (ModuleSheaf Y.base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] (i : ℕ) :
    CohomologyPullbackCompatible P D f i (cohomologyIso X i) (cohomologyIso Y i)
  cohomologyEndomorphism (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (f : X.base ⟶ X.base) [IsProper f.left]
    [HasDerivedCategory.{wX} (ModuleSheaf X.base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)] (i : ℕ) :
    CohomologyPullbackCompatible P D f i (cohomologyIso X i) (cohomologyIso X i)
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
    letI : Etale f.left := Q.V.prop
    letI : IsProper Y.base.hom :=
      inferInstanceAs (IsProper (Q.V.hom ≫ X.base.hom))
    (extendedLambdaModules P).map (Functor.whiskerLeft S.obj (inverseImageTrace Q 𝒪 hQ i)) ≫
        (cohomologyIso X i).hom.app S =
      (cohomologyIso Y i).hom.app ((D.pull f.left).obj S) ≫
        (pointGrade ℓ Ω i).map
          ((boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map
              ((D.pullbackIso f).inv.app S) ≫
            proEtaleTrace ℓ f ((D.realize X).obj S))

/-- The stalk comparison for fixed realization data: the stalk fields of
`CohomologyStalkComparison`. -/
structure StalkComparison (D : RealizationData P (Ω := Ω)) where
  stalkIso (X : SeparatedFiniteType Ω) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X.base.left) :
    etaleStalk P x ≅ D.realize X ⋙ proEtaleStalk ℓ x 0
  stalkPullback {X Y : SeparatedFiniteType Ω} (f : Y.base ⟶ X.base)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)]
    (x : Spec (.of Ω') ⟶ Y.base.left) (S : LisseSystems 𝒪 X.base.left) :
    (etaleStalkComp P x f.left S (D.preservesLisse f.left)).hom ≫
        (stalkIso Y x).hom.app ((D.pull f.left).obj S) =
      (stalkIso X (x ≫ f.left)).hom.app S ≫
        (proEtaleStalkComp ℓ x f ((D.realize X).obj S) 0).hom ≫
        (proEtaleStalk ℓ x 0).map ((D.pullbackIso f).hom.app S)

variable (Ω) in
/-- Realization data whose pullback isomorphisms are the canonical comparisons admit a
cohomology comparison. -/
def CanonicalCohomologyComparison : Prop :=
  ∀ D : RealizationData P (Ω := Ω), D.HasCanonicalPullback →
    Nonempty (CohomologyComparison.{u, wX, wY, wR} P D)

variable (Ω) in
/-- Realization data whose pullback isomorphisms are the canonical comparisons admit a stalk
comparison. -/
def CanonicalStalkComparison : Prop :=
  ∀ D : RealizationData P (Ω := Ω), D.HasCanonicalPullback → Nonempty (StalkComparison P D)

end Setting

/-- `CanonicalPullbackIsIso` in the setting of `CoherentComparisonStatement`. -/
def CanonicalPullbackIsIsoStatement : Prop :=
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
    CanonicalPullbackIsIso P Ω

/-- `CanonicalPullbackCoherent` in the setting of `CoherentComparisonStatement`. -/
def CanonicalPullbackCoherentStatement : Prop :=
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
    CanonicalPullbackCoherent P Ω

/-- `CanonicalCohomologyComparison` in the setting of `CoherentComparisonStatement`. -/
def CanonicalCohomologyComparisonStatement : Prop :=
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
    CanonicalCohomologyComparison.{u, wX, wY, wR} P Ω

/-- `CanonicalStalkComparison` in the setting of `CoherentComparisonStatement`. -/
def CanonicalStalkComparisonStatement : Prop :=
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
    CanonicalStalkComparison P Ω

/-- The coherent realization data with cohomology and stalk comparisons follow from the inputs
about the canonical pullback comparison. -/
def CoherentComparisonReductionStatement : Prop :=
  CanonicalPullbackIsIsoStatement.{u} → CanonicalPullbackCoherentStatement.{u} →
    CanonicalCohomologyComparisonStatement.{u, wX, wY, wR} →
    CanonicalStalkComparisonStatement.{u} → CoherentComparisonStatement.{u, wX, wY, wR}

end Langlands.Geometry.LambdaAdicRealization
