import Langlands.Geometry.LambdaAdicComparison

/-!
# Inputs for the λ-adic comparison

The fields of `ComparisonData` that only involve canonical objects (the inverse image of lisse
systems, the level units, the ambient realization and the Library's étale cohomology) are stated
separately from the fields that involve the chosen pullback isomorphisms of the realization.
`LambdaAdicComparisonReductionStatement` assembles `LambdaAdicComparisonStatement` from them.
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
noncomputable local instance (priority := 30000) inputDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable (𝒪 : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] in
/-- The inverse image along any morphism of schemes sends lisse reduction systems to lisse
reduction systems. -/
def PreservesLisse : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (S : LisseSystems 𝒪 Y),
    IsLisseReductionSystem (S.obj ⋙ inverseImage f 𝒪)

section Setting

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)

variable {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable (Ω) in
/-- On every level of a lisse system on a separated finite-type scheme, the unit of extension
of scalars from the discrete to the condensed integral coefficients is an isomorphism. -/
def LevelUnitsIso : Prop :=
  ∀ (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left) (n : ℕᵒᵖ),
    IsIso ((levelUnit P X.base.left).app (S.obj.obj n))

variable (Ω) in
/-- The ambient realization of a lisse system on a separated finite-type scheme is bounded
constructible. -/
def AmbientBounded : Prop :=
  ∀ (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left),
    ProEtale.boundedConstructible (rationalRing ℓ X.base.left)
      ((ambientRealization P X.base.left).obj S.obj)

/-- The compactly supported pro-étale cohomology of the realization of a lisse system on a
proper scheme vanishes in negative degrees. -/
def CohomologyNegative (h : AmbientBounded P Ω) : Prop :=
  ∀ (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (S : LisseSystems 𝒪 X.base.left) (i : ℤ),
    i < 0 → IsZero ((proEtaleCohomology ℓ X i).obj ((realizationFunctor P X.base.left (h X)).obj S))

/-- The derived stalks of the realization of a lisse system at geometric points vanish outside
degree zero. -/
def StalkOffZero (h : AmbientBounded P Ω) : Prop :=
  ∀ (X : SeparatedFiniteType Ω) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X.base.left) (i : ℤ), i ≠ 0 →
    ∀ S : LisseSystems 𝒪 X.base.left,
      IsZero ((proEtaleStalk ℓ x i).obj ((realizationFunctor P X.base.left (h X)).obj S))

omit [Fact ℓ.Prime] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] in
variable (𝒪 K Ω) in
/-- The λ-adic étale cohomology of a lisse system on a proper scheme is finite-dimensional
after inverting the uniformizer. -/
def CohomologyFiniteDimensional : Prop :=
  ∀ (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (S : LisseSystems 𝒪 X.base.left) (i : ℕ),
    FiniteDimensional K (lambdaSpace K (S.obj ⋙ cohomology X.base.left 𝒪 i))

omit [Fact ℓ.Prime] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] in
variable (𝒪 K Ω) in
/-- The λ-adic étale cohomology of a lisse system on a proper scheme vanishes in all large
degrees, after inverting the uniformizer. -/
def CohomologyEventuallyZero : Prop :=
  ∀ (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (S : LisseSystems 𝒪 X.base.left),
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → Subsingleton (lambdaSpace K (S.obj ⋙ cohomology X.base.left 𝒪 i))

set_option maxHeartbeats 600000 in
/-- The cohomology and stalk comparisons for fixed realization data, with the squares relating
them to the actual cohomological and stalk maps and to the pullback isomorphisms of `D`. These
are the data fields of `ComparisonData` besides the realization, with their compatibilities. -/
structure CohomologyStalkComparison (D : RealizationData P (Ω := Ω)) where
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
/-- Given the canonical inputs that `RealizationData` records as properties, there are
realization data with coherent pullback isomorphisms together with cohomology and stalk
comparisons compatible with them. -/
def CoherentComparison : Prop :=
  PreservesLisse 𝒪 → LevelUnitsIso P Ω → AmbientBounded P Ω →
    ∃ D : RealizationData P (Ω := Ω), Nonempty (CohomologyStalkComparison.{u, wX, wY, wR} P D)

end Setting

/-- The inverse image of lisse reduction systems, for every local coefficient ring. -/
def LisseInverseImageStatement : Prop :=
  ∀ (𝒪 : Type u) [CommRing 𝒪] [IsLocalRing 𝒪], PreservesLisse 𝒪

/-- `LevelUnitsIso` in the setting of `LambdaAdicComparisonStatement`. -/
def LevelUnitsIsoStatement : Prop :=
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
    LevelUnitsIso P Ω

/-- `AmbientBounded` in the setting of `LambdaAdicComparisonStatement`. -/
def AmbientBoundedStatement : Prop :=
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
    AmbientBounded P Ω

/-- `CohomologyNegative` in the setting of `LambdaAdicComparisonStatement`. -/
def CohomologyNegativeStatement : Prop :=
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
    ∀ h : AmbientBounded P Ω, CohomologyNegative P h

/-- `StalkOffZero` in the setting of `LambdaAdicComparisonStatement`. -/
def StalkOffZeroStatement : Prop :=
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
    ∀ h : AmbientBounded P Ω, StalkOffZero P h

/-- `CohomologyFiniteDimensional` in the setting of `LambdaAdicComparisonStatement`. -/
def CohomologyFiniteDimensionalStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ringChar k ≠ ℓ → CohomologyFiniteDimensional 𝒪 K Ω

/-- `CohomologyEventuallyZero` in the setting of `LambdaAdicComparisonStatement`. -/
def CohomologyEventuallyZeroStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ringChar k ≠ ℓ → CohomologyEventuallyZero 𝒪 K Ω

/-- `CoherentComparison` in the setting of `LambdaAdicComparisonStatement`. -/
def CoherentComparisonStatement : Prop :=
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
    CoherentComparison.{u, wX, wY, wR} P Ω

/-- The λ-adic comparison follows from the separate inputs. -/
def LambdaAdicComparisonReductionStatement : Prop :=
  LisseInverseImageStatement.{u} → LevelUnitsIsoStatement.{u} → AmbientBoundedStatement.{u} →
    CohomologyNegativeStatement.{u} → StalkOffZeroStatement.{u} →
    CohomologyFiniteDimensionalStatement.{u} → CohomologyEventuallyZeroStatement.{u} →
    CoherentComparisonStatement.{u, wX, wY, wR} → LambdaAdicComparisonStatement.{u, wX, wY, wR}

end Langlands.Geometry.LambdaAdicRealization
