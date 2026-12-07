import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Global.AdelicSquareIntegrableInducedForms

/-! # Eisenstein series of smooth finite-level sections on finite central coverings

Statements of the smooth finite-level versions of Bernstein–Lapid, Theorem 2.3
(1), (3), (4) and (6), over a number field. The regular domain is shared by the
sections with fixed inducing data.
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

section Sections

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (π : E →* AdelicGroupPoints F G)
  (Γ : Subgroup E)

/-- A smooth finite-level function on `Γ \ E` with finite action of the
archimedean enveloping center and moderate growth through the covering projection. -/
def IsCoverSmoothAutomorphicFunctionOn (φ : E → ℂ) : Prop :=
  IsLeftInvariantUnder Γ φ ∧ IsSmoothFunction π φ ∧
    IsCenterFinite hsmooth hcalc π φ ∧ HasModerateGrowth rho π φ

/-- Smooth sections of common right level `L` and annihilated by the ideal `J`
of the archimedean enveloping center. Annihilation is imposed on every archimedean slice. -/
def coverSmoothSectionsAtLevel (L : Subgroup E)
    (J : Ideal (AdelicEnvelopingCenter F G hsmooth)) : Set (E → ℂ) :=
  {φ | IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π Γ φ ∧
    IsRightInvariantUnder L φ ∧
    ∀ z ∈ J, ∀ (e : E) (h : InfinitePlotSmoothFunctions F G),
      IsArchimedeanSlice π φ e h.val →
      (plotSmoothCenterAction F G hsmooth hcalc z h).val 1 = 0}

variable {P M : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G) (l : M ⟶ P) (σ : rationalSubgroup F G →* E)

/-- Inducing data for a split torus Levi. The continuous character is defined on a
maximal abelian subgroup of the inverse image of the adelic torus, is trivial on the
rational Levi lift, and is faithful on the covering kernel. -/
def IsCoverTorusInducingCharacter (H : Subgroup E) (χ : H →* ℂˣ) : Prop :=
  IsSplitTorus M ∧
    ((map F M G (l ≫ p)).toMonoidHom.range).comap π ⊓ Subgroup.centralizer (H : Set E) = H ∧
    π.ker ≤ H ∧
    ((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map σ ≤ H ∧
    Continuous χ ∧
    (∀ h : H, (h : E) ∈
      ((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map σ → χ h = 1) ∧
    Set.InjOn χ {h : H | (h : E) ∈ π.ker}

variable {p} [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}

/-- Smooth sections induced from the character `χ` using the half-modulus of `P`.
The finite level may vary with the section. -/
def coverSmoothTorusSections (hK : IsIwasawaCompact p K) (H : Subgroup E) (χ : H →* ℂˣ) :
    Set (E → ℂ) :=
  {φ | IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π Γ φ ∧
    ∀ (h : H) (g : E),
      φ (h * g) = (χ h : ℂ) * hK.heightPower (halfModulusParameter F P) (π h) * φ g}

end Sections

/-- A continuation is meromorphic in linear coordinates at each cover point, with
holomorphy domain `D`, and agrees with the original operation in a sufficiently
regular chamber. -/
def IsCoverMeromorphicContinuationOn {X : Type*} [AddCommGroup X] [Module ℂ X]
    {E : Type v} (regular : ℝ → X → Prop) (original continued : X → E → ℂ) (D : Set X) : Prop :=
  (∀ g, IsMeromorphicInCoordinatesOn (fun lam => continued lam g) D) ∧
    ∃ R₀ : ℝ, ∀ lam, regular R₀ lam → continued lam = original lam

/-- The regular values of representatives of an operation on `S` at `φ, λ`.
Each representative family has a domain of holomorphy common to `S`. -/
def coverMeromorphicContinuationValues {X : Type*} [AddCommGroup X] [Module ℂ X]
    {E : Type v} (S : Set (E → ℂ)) (regular : ℝ → X → Prop)
    (original : (E → ℂ) → X → E → ℂ) (φ : E → ℂ) (lam : X) : Set (E → ℂ) :=
  {value | ∃ (continued : (E → ℂ) → X → E → ℂ) (D : Set X),
    (∀ ψ ∈ S, IsCoverMeromorphicContinuationOn regular (original ψ) (continued ψ) D) ∧
      lam ∈ D ∧ continued φ lam = value}

section EisensteinContinuation

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- The smooth version of Bernstein–Lapid, Theorem 2.3 (1) and the corollary
of §8.6 for a space `S` of sections. One domain `D` serves every section.
Near each parameter, the continuation of an individual section is meromorphic
in a Fréchet space of smooth functions of uniform moderate growth. -/
def CoverSmoothEisensteinMeromorphicContinuationFor (hK : IsIwasawaCompact p K)
    (regular : ℝ → ComplexCharacterParameter F P → Prop) (S : Set (E → ℂ)) : Prop :=
  ∃ (E' : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ)
    (D : Set (ComplexCharacterParameter F P)),
    ∀ φ ∈ S,
      IsCoverMeromorphicContinuationOn regular (eisensteinSeries hK π σ φ) (E' φ) D ∧
      (∀ lam ∈ D, IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π σ.range (E' φ lam)) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
        ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
          ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
            ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
              let D' : Set W := {s | e s.val ∈ D}
              IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                  E' φ (e s.val)

end EisensteinContinuation

section IntertwiningAndFunctionalEquation

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {E : Type v} (S S' : Set (E → ℂ)) (regularP : ℝ → X → Prop)

/-- The smooth version of Bernstein–Lapid, Theorem 2.3 (3) for a pair of spaces
of sections. The meromorphy is pointwise on the cover, with one regular domain
for `S` and regular values in the conjugate space `S'`. -/
def CoverSmoothIntertwiningMeromorphicContinuationFor
    (original : (E → ℂ) → X → E → ℂ) : Prop :=
  ∃ (M' : (E → ℂ) → X → E → ℂ) (D : Set X),
    ∀ φ ∈ S, IsCoverMeromorphicContinuationOn regularP (original φ) (M' φ) D ∧
      ∀ lam ∈ D, M' φ lam ∈ S'

/-- The smooth version of Bernstein–Lapid, Theorem 2.3 (4). The functional
equation holds for every choice of representatives, wherever the three
continued operations can be evaluated. -/
def CoverSmoothEisensteinFunctionalEquationFor (regularQ : ℝ → Y → Prop)
    (eisensteinP intertwining : (E → ℂ) → X → E → ℂ)
    (eisensteinQ : (E → ℂ) → Y → E → ℂ) (weyl : X → Y) : Prop :=
  ∀ φ ∈ S, ∀ lam,
    ∀ EP ∈ coverMeromorphicContinuationValues {φ} regularP eisensteinP φ lam,
    ∀ M' ∈ coverMeromorphicContinuationValues {φ} regularP intertwining φ lam ∩ S',
    ∀ EQ ∈ coverMeromorphicContinuationValues S' regularQ eisensteinQ M' (weyl lam),
      EP = EQ

end IntertwiningAndFunctionalEquation

section RootHyperplanes

variable {F : Type u} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) {E : Type v}

/-- The smooth version of Bernstein–Lapid, Theorem 2.3 (6) for the continuation
of a series or integral. The local clearing product for one section is shared
by all evaluation points of the covering. -/
def CoverSmoothRootHyperplaneSingularitiesFor (S : Set (E → ℂ))
    (original : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ) : Prop :=
  ∀ φ ∈ S, ∀ (continued : ComplexCharacterParameter F P → E → ℂ)
    (D : Set (ComplexCharacterParameter F P)),
    IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT) (original φ) continued D →
    ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
      ∃ (roots : Finset (characterLattice A)) (m : ℕ) (W : Set (Fin n → ℂ)),
        (roots : Set (characterLattice A)) ⊆ r.unipotentRoots ∧ IsOpen W ∧ s₀ ∈ W ∧
        ∀ g : E, ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
          ∀ s ∈ W, e s ∈ D →
            h s = (∏ β ∈ roots, r.rootFunctional hA hT β (e s - e s₀)) ^ m * continued (e s) g

end RootHyperplanes

/-- Smooth Eisenstein continuation and root-hyperplane singularities for a parabolic of a
connected reductive group, on a finite central covering of its adelic points. The fixed level
and center ideal give inducing spaces for arbitrary parabolics. A fixed inducing character
on a split torus Levi gives an inducing space across all finite levels. -/
def CoverSmoothEisensteinSeriesStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
      let Γ := parabolicCoverSubgroup σ iU l jU
      let continuation := CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN
        hrho π σ hK (r.IsRegularParameter hA hT)
      let singularities := fun S =>
        CoverSmoothRootHyperplaneSingularitiesFor r hA hT S (eisensteinSeries hK π σ)
      (∀ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
        IsFiniteLevelSubgroup π L → L ≤ K.comap π →
        Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
          let S := coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J
          continuation S ∧ singularities S) ∧
      ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
        let S := coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ
        continuation S ∧ singularities S

/-- Smooth intertwining continuation, functional equation and root-hyperplane singularities
for associated parabolics. For fixed level and center ideal, both parabolics use the same
level and ideal. In the torus case the target uses the conjugate inducing character. -/
def CoverSmoothIntertwiningStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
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
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      let Γ := parabolicCoverSubgroup σ iU l jU
      let Γ' := parabolicCoverSubgroup σ iV l' jV
      let regularP := r.IsRegularParameter hA hT
      let regularQ := r'.IsRegularParameter hA' hT'
      let original := intertwiningOperator hK hK' π σ iU l iV jV c π' w
      let conclusions := fun S S' =>
        CoverSmoothIntertwiningMeromorphicContinuationFor S S' regularP original ∧
        CoverSmoothEisensteinFunctionalEquationFor S S' regularP regularQ
          (eisensteinSeries hK π σ) original (eisensteinSeries hK' π σ) (weylParameter l c π') ∧
        CoverSmoothRootHyperplaneSingularitiesFor r hA hT S original
      (∀ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
        IsFiniteLevelSubgroup π L → L ≤ K.comap π →
        Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) →
          conclusions (coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J)
            (coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ' L J)) ∧
      ∀ (H H' : Subgroup E) (χ : H →* ℂˣ) (χ' : H' →* ℂˣ),
        IsCoverTorusInducingCharacter π p l σ H χ →
        IsCoverTorusInducingCharacter π q l' σ H' χ' →
        let x := σ (rationalInnerPoint F G w)
        H' = H.map (MulAut.conj x).toMonoidHom →
        (∀ (h : H) (h' : H'), (h' : E) = x * h * x⁻¹ → χ' h' = χ h) →
          conclusions (coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ)
            (coverSmoothTorusSections hsmooth hcalc rho π Γ' hK' H' χ')

/-- Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), in the smooth finite-level
number field formulation on finite central coverings, including the identity covering. -/
def CoverSmoothEisensteinTheoremStatement : Prop :=
  CoverSmoothEisensteinSeriesStatement.{u, v} ∧ CoverSmoothIntertwiningStatement.{u, v}

end Langlands.Covering.CentralCover
