import Langlands.Covering.CentralCoverEisensteinFunctionalEquationReduction

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace

universe u v w z

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]

/-- The regular target comparison for a finite meromorphic family of covering
inducing sections. This form is preserved by finite compact cutoffs. -/
def CoverFamilyRegularComparison
    (iU : U ⟶ P) (l : M ⟶ P) {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (iV : V ⟶ Q) (l' : M' ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
    (proj : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth) : Prop :=
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  ∀ {Ix : Type w} [Fintype Ix] (φ : Ix → E → ℂ) (b : Ix → ComplexCharacterParameter F P → ℂ)
    (Db : Set (ComplexCharacterParameter F P)),
    (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU) Kinf rho (φ i)) →
    (∀ i, IsMeromorphicInCoordinatesOn (b i) Db) →
    ∀ (EP : ComplexCharacterParameter F P → E → ℂ) (DP : Set (ComplexCharacterParameter F P)),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => EP lam g) DP) →
      (∃ Rp : ℝ, ∀ lam, r.IsRegularParameter hA hT Rp lam → ∀ g,
        EP lam g = ∑ i, b i lam * eisensteinSeries hK π σ (φ i) lam g) →
    ∀ {Jx : Type z} [Fintype Jx] (ψ : Jx → E → ℂ) (coeff : Jx → ComplexCharacterParameter F P → ℂ)
      (D : Set (ComplexCharacterParameter F P)),
      (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV) Kinf rho (ψ i)) →
      (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) →
      (∃ Rm : ℝ, ∀ lam, r.IsRegularParameter hA hT Rm lam → ∀ g,
        ∑ i, b i lam * intertwiningOperator hK hK' π σ iU l iV jV c proj n (φ i) lam g =
          ∑ i, coeff i lam * ψ i g) →
    ∀ R : ℝ,
      ∃ (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
        (O : Set (Fin m → ℂ)), IsOpen O ∧ O.Nonempty ∧
        ∀ x ∈ O, r'.IsRegularParameter hA' hT' R (weylParameter l c proj (e x)) ∧ ∀ g,
          EP (e x) g = ∑ i, coeff i (e x) * eisensteinSeries hK' π σ (ψ i) (weylParameter l c proj (e x)) g

end Langlands.Covering.CentralCover
