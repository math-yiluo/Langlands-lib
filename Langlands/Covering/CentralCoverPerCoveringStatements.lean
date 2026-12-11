import Langlands.Covering.CentralCoverTorusCommonDomainStatement

/-! # Per-covering forms of the smooth Eisenstein statements

The statements `CoverSmoothEisensteinTheoremStatement` and `CoverTorusCommonDomainStatement`
quantify over all finite central coverings. This module states them for one covering datum
`F G E π σ`, splits the smooth statements into their fixed-level and split torus parts, and
states the reduction of the split torus parts for one covering to the fixed-level parts, local
Fréchet meromorphy of the fixed-level intertwining continuation, and the common domain of
holomorphy for that covering. The equivalences with the statements over all coverings and the
consequences of the reduction are proved here.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

section IntertwiningFrechet

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {E : Type v} [Group E] [TopologicalSpace E] {N d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (π : E →* AdelicGroupPoints F G) {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Intertwining continuation from `S` to `S'` with one domain `D` for `S`, values in `S'` on
`D`, and local Fréchet meromorphy of the continuation of each section. The Fréchet space is
`UniformGrowthFrechetSpace` for the trivial homomorphism on the rational points, so that no
left invariance is imposed on its elements. -/
def CoverSmoothIntertwiningFrechetContinuationFor (regular : ℝ → X → Prop)
    (S S' : Set (E → ℂ)) (original : (E → ℂ) → X → E → ℂ) : Prop :=
  ∃ (M' : (E → ℂ) → X → E → ℂ) (D : Set X),
    ∀ φ ∈ S,
      IsCoverMeromorphicContinuationOn regular (original φ) (M' φ) D ∧
      (∀ lam ∈ D, M' φ lam ∈ S') ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
        ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
          ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
            ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π
                (1 : rationalSubgroup F G →* E) hN hrho R L,
              let D' : Set W := {s | e s.val ∈ D}
              IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                  (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = M' φ (e s.val)

end IntertwiningFrechet

section PerCovering

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffine G.X.left]
  (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- The fixed-level part of `CoverSmoothEisensteinSeriesStatement` for the covering `π` with
rational lift `σ`: smooth Eisenstein continuation and root-hyperplane singularities for the
sections of one finite level annihilated by one ideal of finite codimension. -/
def CoverSmoothEisensteinSeriesFixedLevelFor : Prop :=
  ∀ (P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (jU : parabolicUnipotentImage F p iU →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      IsFiniteLevelSubgroup π L → L ≤ K.comap π →
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
        let S := coverSmoothSectionsAtLevel hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) L J
        CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK
            (r.IsRegularParameter hA hT) S ∧
          CoverSmoothRootHyperplaneSingularitiesFor r hA hT S (eisensteinSeries hK π σ)

/-- The split torus part of `CoverSmoothEisensteinSeriesStatement` for the covering `π` with
rational lift `σ`: smooth Eisenstein continuation, with one domain for the sections of every
finite level, and root-hyperplane singularities for a fixed inducing character. -/
def CoverSmoothEisensteinSeriesTorusFor : Prop :=
  ∀ (P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (jU : parabolicUnipotentImage F p iU →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
      let S := coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ
      CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK
          (r.IsRegularParameter hA hT) S ∧
        CoverSmoothRootHyperplaneSingularitiesFor r hA hT S (eisensteinSeries hK π σ)

/-- The fixed-level part of `CoverSmoothIntertwiningStatement` for the covering `π` with
rational lift `σ`: intertwining continuation, functional equation and root-hyperplane
singularities, both parabolics using the same level and ideal. -/
def CoverSmoothIntertwiningFixedLevelFor : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom]
    (P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    l' ≫ π' = 𝟙 M' → IsWeylConjugation p l q l' w c →
    ∀ (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      IsFiniteLevelSubgroup π L → L ≤ K.comap π →
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
        let S := coverSmoothSectionsAtLevel hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) L J
        let S' := coverSmoothSectionsAtLevel hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iV l' jV) L J
        let original := intertwiningOperator hK hK' π σ iU l iV jV c π' w
        CoverSmoothIntertwiningMeromorphicContinuationFor S S' (r.IsRegularParameter hA hT)
            original ∧
          CoverSmoothEisensteinFunctionalEquationFor S S' (r.IsRegularParameter hA hT)
            (r'.IsRegularParameter hA' hT') (eisensteinSeries hK π σ) original
            (eisensteinSeries hK' π σ) (weylParameter l c π') ∧
          CoverSmoothRootHyperplaneSingularitiesFor r hA hT S original

/-- Local Fréchet meromorphy of the fixed-level intertwining continuation for the covering `π`
with rational lift `σ`: for the fixed-level data of `CoverSmoothIntertwiningFixedLevelFor`, the
intertwining operator has a continuation with one domain for the sections of level `L`
annihilated by `J`, values in the corresponding sections for the second parabolic, and local
Fréchet meromorphy of the continuation of each section. -/
def CoverSmoothIntertwiningFrechetFixedLevelFor : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom]
    (P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (_hA' : IsSplitTorus A'.toGrp) (_hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    l' ≫ π' = 𝟙 M' → IsWeylConjugation p l q l' w c →
    ∀ (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      IsFiniteLevelSubgroup π L → L ≤ K.comap π →
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
        let S := coverSmoothSectionsAtLevel hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) L J
        let S' := coverSmoothSectionsAtLevel hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iV l' jV) L J
        CoverSmoothIntertwiningFrechetContinuationFor hsmooth hcalc rho hN hrho π
          (r.IsRegularParameter hA hT) S S' (intertwiningOperator hK hK' π σ iU l iV jV c π' w)

/-- The split torus part of `CoverSmoothIntertwiningStatement` for the covering `π` with
rational lift `σ`: intertwining continuation, functional equation and root-hyperplane
singularities for a fixed inducing character, the target using the conjugate character. -/
def CoverSmoothIntertwiningTorusFor : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom]
    (P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    l' ≫ π' = 𝟙 M' → IsWeylConjugation p l q l' w c →
    ∀ (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (H H' : Subgroup E) (χ : H →* ℂˣ) (χ' : H' →* ℂˣ),
      IsCoverTorusInducingCharacter π p l σ H χ →
      IsCoverTorusInducingCharacter π q l' σ H' χ' →
      let x := σ (rationalInnerPoint F G w)
      H' = H.map (MulAut.conj x).toMonoidHom →
      (∀ (h : H) (h' : H'), (h' : E) = x * h * x⁻¹ → χ' h' = χ h) →
        let S := coverSmoothTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) hK H χ
        let S' := coverSmoothTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iV l' jV) hK' H' χ'
        let original := intertwiningOperator hK hK' π σ iU l iV jV c π' w
        CoverSmoothIntertwiningMeromorphicContinuationFor S S' (r.IsRegularParameter hA hT)
            original ∧
          CoverSmoothEisensteinFunctionalEquationFor S S' (r.IsRegularParameter hA hT)
            (r'.IsRegularParameter hA' hT') (eisensteinSeries hK π σ) original
            (eisensteinSeries hK' π σ) (weylParameter l c π') ∧
          CoverSmoothRootHyperplaneSingularitiesFor r hA hT S original

/-- `CoverTorusEisensteinCommonDomainStatement` for the covering `π` with rational lift `σ`:
one domain of holomorphy for the Eisenstein series of all compact-finite torus sections of
every finite level. -/
def CoverTorusEisensteinCommonDomainStatementFor
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E) : Prop :=
  ∀ (P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (jU : parabolicUnipotentImage F p iU →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
      CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK
        (r.IsRegularParameter hA hT)
        (coverCompactFiniteTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) hK H χ)

/-- `CoverTorusIntertwiningCommonDomainStatement` for the covering `π` with rational lift `σ`:
one domain of holomorphy for the intertwining operators of all compact-finite torus sections of
every finite level, with values among the smooth sections for the conjugate character. -/
def CoverTorusIntertwiningCommonDomainStatementFor
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E) : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom]
    (P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (_hA' : IsSplitTorus A'.toGrp) (_hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    l' ≫ π' = 𝟙 M' → IsWeylConjugation p l q l' w c →
    ∀ (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (H H' : Subgroup E) (χ : H →* ℂˣ) (χ' : H' →* ℂˣ),
      IsCoverTorusInducingCharacter π p l σ H χ →
      IsCoverTorusInducingCharacter π q l' σ H' χ' →
      let x := σ (rationalInnerPoint F G w)
      H' = H.map (MulAut.conj x).toMonoidHom →
      (∀ (h : H) (h' : H'), (h' : E) = x * h * x⁻¹ → χ' h' = χ h) →
        CoverSmoothIntertwiningMeromorphicContinuationFor
          (coverCompactFiniteTorusSections hsmooth hcalc rho π
            (parabolicCoverSubgroup σ iU l jU) hK H χ)
          (coverSmoothTorusSections hsmooth hcalc rho π
            (parabolicCoverSubgroup σ iV l' jV) hK' H' χ')
          (r.IsRegularParameter hA hT)
          (intertwiningOperator hK hK' π σ iU l iV jV c π' w)

/-- The fixed-level parts of the smooth statements for one covering. -/
def CoverSmoothFixedLevelFor : Prop :=
  CoverSmoothEisensteinSeriesFixedLevelFor F G E π σ ∧
    CoverSmoothIntertwiningFixedLevelFor F G E π σ

/-- The split torus parts of the smooth statements for one covering. -/
def CoverSmoothTorusFor : Prop :=
  CoverSmoothEisensteinSeriesTorusFor F G E π σ ∧ CoverSmoothIntertwiningTorusFor F G E π σ

/-- `CoverSmoothEisensteinTheoremStatement` for the covering `π` with rational lift `σ`:
Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), for smooth sections of fixed level and
for split torus inducing data. -/
def CoverSmoothEisensteinTheoremStatementFor
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E) : Prop :=
  CoverSmoothFixedLevelFor F G E π σ ∧ CoverSmoothTorusFor F G E π σ

/-- `CoverTorusCommonDomainStatement` for the covering `π` with rational lift `σ`. -/
def CoverTorusCommonDomainStatementFor
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E) : Prop :=
  CoverTorusEisensteinCommonDomainStatementFor F G E π σ ∧
    CoverTorusIntertwiningCommonDomainStatementFor F G E π σ

end PerCovering

/-- The fixed-level parts of `CoverSmoothEisensteinTheoremStatement`, for every finite central
covering with a rational lift. -/
def CoverSmoothFixedLevelStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
    IsFiniteCentralCovering π → IsRationalLift π σ → CoverSmoothFixedLevelFor F G E π σ

/-- Local Fréchet meromorphy of the fixed-level intertwining continuation, for every finite
central covering with a rational lift. -/
def CoverSmoothIntertwiningFrechetFixedLevelStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
    IsFiniteCentralCovering π → IsRationalLift π σ →
      CoverSmoothIntertwiningFrechetFixedLevelFor F G E π σ

/-- Reduction of the split torus parts for one covering: on a finite central covering with a
rational lift, the `K_∞`-finite theorem on all finite central coverings, the fixed-level parts
for the covering, local Fréchet meromorphy of the fixed-level intertwining continuation for the
covering and the common domain of holomorphy for the covering imply the split torus parts for
the covering. -/
def CoverSmoothTorusReductionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
    IsFiniteCentralCovering π → IsRationalLift π σ →
    CoverEisensteinTheoremStatement.{u, v} →
    CoverSmoothFixedLevelFor F G E π σ →
    CoverSmoothIntertwiningFrechetFixedLevelFor F G E π σ →
    CoverTorusCommonDomainStatementFor F G E π σ →
    CoverSmoothTorusFor F G E π σ

/-- The smooth statement over all finite central coverings is the per-covering statement for
every finite central covering with a rational lift. -/
theorem coverSmoothEisensteinTheoremStatement_iff_forall :
    CoverSmoothEisensteinTheoremStatement.{u, v} ↔
      ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
        [IsAffineHom G.X.hom] [IsAffine G.X.left]
        (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
        (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
        IsFiniteCentralCovering π → IsRationalLift π σ →
          CoverSmoothEisensteinTheoremStatementFor F G E π σ := by
  constructor
  · intro h F _ _ G _ _ E _ _ _ π σ hπ hσ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro P M U A _ _ p _ iU l a r _ _ _ hA hT hG hU jU hjU K hK N d rho hN hrho hsmooth
        hcalc hKmax
      exact (h.1 F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho
        hsmooth hcalc hKmax).1
    · intro _ P M U Q M' V A A' _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _
        hA' hT' π' w c hG hU hV hmul hπ' hw jU jV hjU hjV K hK hK' N d rho hsmooth hcalc
        hKmax hrho
      exact (h.2 F G P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU
        hV hmul hπ' hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc hKmax hrho).1
    · intro P M U A _ _ p _ iU l a r _ _ _ hA hT hG hU jU hjU K hK N d rho hN hrho hsmooth
        hcalc hKmax
      exact (h.1 F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho
        hsmooth hcalc hKmax).2
    · intro _ P M U Q M' V A A' _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _
        hA' hT' π' w c hG hU hV hmul hπ' hw jU jV hjU hjV K hK hK' N d rho hsmooth hcalc
        hKmax hrho
      exact (h.2 F G P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU
        hV hmul hπ' hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc hKmax hrho).2
  · intro h
    refine ⟨?_, ?_⟩
    · intro F _ _ G P M U A _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU
        K hK N d rho hN hrho hsmooth hcalc hKmax
      have hF := h F G E π σ hπ hσ
      exact ⟨hF.1.1 P M U A p iU l a r hA hT hG hU jU hjU K hK rho hN hrho hsmooth hcalc
        hKmax, hF.2.1 P M U A p iU l a r hA hT hG hU jU hjU K hK rho hN hrho hsmooth hcalc
        hKmax⟩
    · intro F _ _ G P M U Q M' V A A' _ _ _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a'
        r' _ _ _ hA' hT' π' w c hG hU hV hmul hπ' hw E _ _ _ π σ jU jV hπ hσ hjU hjV K hK hK'
        N d rho hsmooth hcalc hKmax hrho
      have hF := h F G E π σ hπ hσ
      exact ⟨hF.1.2 P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV
        hmul hπ' hw jU jV hjU hjV K hK hK' rho hsmooth hcalc hKmax hrho,
        hF.2.2 P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV
        hmul hπ' hw jU jV hjU hjV K hK hK' rho hsmooth hcalc hKmax hrho⟩

/-- The common-domain statement over all finite central coverings is the per-covering statement
for every finite central covering with a rational lift. -/
theorem coverTorusCommonDomainStatement_iff_forall :
    CoverTorusCommonDomainStatement.{u, v} ↔
      ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
        [IsAffineHom G.X.hom] [IsAffine G.X.left]
        (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
        (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
        IsFiniteCentralCovering π → IsRationalLift π σ →
          CoverTorusCommonDomainStatementFor F G E π σ := by
  constructor
  · intro h F _ _ G _ _ E _ _ _ π σ hπ hσ
    refine ⟨?_, ?_⟩
    · intro P M U A _ _ p _ iU l a r _ _ _ hA hT hG hU jU hjU K hK N d rho hN hrho hsmooth
        hcalc hKmax
      exact h.1 F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho
        hsmooth hcalc hKmax
    · intro _ P M U Q M' V A A' _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _
        hA' hT' π' w c hG hU hV hmul hπ' hw jU jV hjU hjV K hK hK' N d rho hsmooth hcalc
        hKmax hrho
      exact h.2 F G P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU
        hV hmul hπ' hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc hKmax hrho
  · intro h
    refine ⟨?_, ?_⟩
    · intro F _ _ G P M U A _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU
        K hK N d rho hN hrho hsmooth hcalc hKmax
      exact (h F G E π σ hπ hσ).1 P M U A p iU l a r hA hT hG hU jU hjU K hK rho hN hrho
        hsmooth hcalc hKmax
    · intro F _ _ G P M U Q M' V A A' _ _ _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a'
        r' _ _ _ hA' hT' π' w c hG hU hV hmul hπ' hw E _ _ _ π σ jU jV hπ hσ hjU hjV K hK hK'
        N d rho hsmooth hcalc hKmax hrho
      exact (h F G E π σ hπ hσ).2 P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT'
        π' w c hG hU hV hmul hπ' hw jU jV hjU hjV K hK hK' rho hsmooth hcalc hKmax hrho

/-- The fixed-level statement is a part of the smooth statement. -/
theorem coverSmoothFixedLevel_of_smooth (h : CoverSmoothEisensteinTheoremStatement.{u, v}) :
    CoverSmoothFixedLevelStatement.{u, v} := fun F _ _ G _ _ E _ _ _ π σ hπ hσ =>
  (coverSmoothEisensteinTheoremStatement_iff_forall.mp h F G E π σ hπ hσ).1

/-- For one covering, the reduction, the `K_∞`-finite theorem, the fixed-level parts, the
fixed-level Fréchet meromorphy of the intertwining continuation and the common domain give the
per-covering smooth statement. -/
theorem coverSmoothEisensteinTheoremStatementFor_of_torusReduction
    (hred : CoverSmoothTorusReductionStatement.{u, v})
    (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hBL : CoverEisensteinTheoremStatement.{u, v})
    (hfix : CoverSmoothFixedLevelFor F G E π σ)
    (hfrechet : CoverSmoothIntertwiningFrechetFixedLevelFor F G E π σ)
    (hdom : CoverTorusCommonDomainStatementFor F G E π σ) :
    CoverSmoothEisensteinTheoremStatementFor F G E π σ :=
  ⟨hfix, hred F G E π σ hπ hσ hBL hfix hfrechet hdom⟩

/-- The smooth statement over all finite central coverings follows from the reduction, the
`K_∞`-finite theorem, the fixed-level statement, the fixed-level Fréchet meromorphy of the
intertwining continuation and the common domain over all finite central coverings. -/
theorem coverSmoothEisensteinTheorem_of_torusReduction
    (hred : CoverSmoothTorusReductionStatement.{u, v})
    (hBL : CoverEisensteinTheoremStatement.{u, v})
    (hfix : CoverSmoothFixedLevelStatement.{u, v})
    (hfrechet : CoverSmoothIntertwiningFrechetFixedLevelStatement.{u, v})
    (hdom : CoverTorusCommonDomainStatement.{u, v}) :
    CoverSmoothEisensteinTheoremStatement.{u, v} :=
  coverSmoothEisensteinTheoremStatement_iff_forall.mpr fun F _ _ G _ _ E _ _ _ π σ hπ hσ =>
    coverSmoothEisensteinTheoremStatementFor_of_torusReduction hred F G E π σ hπ hσ hBL
      (hfix F G E π σ hπ hσ) (hfrechet F G E π σ hπ hσ)
      (coverTorusCommonDomainStatement_iff_forall.mp hdom F G E π σ hπ hσ)

end Langlands.Covering.CentralCover
