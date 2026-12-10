import Langlands.Covering.CentralCoverTorusIntertwiningSingularities
import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Analysis.Meromorphic.LineJetDivision

/-! # Detection by the constant term along `P` for torus Eisenstein series on coverings

For split torus inducing data on a finite central covering, the constant term along the
unipotent radical of `P` detects the derivatives of a locally regularized continuation of the
Eisenstein series of a compact-finite section: a finite combination of line jets of the
regularized family whose constant term along `P` vanishes is zero
(`CoverTorusConstantTermDetectionStatement`; Mœglin–Waldspurger I.3.4, with II.1.7 and IV.1.9
(b), (d)). The module also defines the constant term along `P` used by the statement
(`coverParabolicConstantTerm`). The statement is not proved here.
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

section ConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G P U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {E : Type v} [Group E]

/-- The constant term `f_P(x) = ∫_{U(F) \ U(𝔸)} f(ι_U(u) x) du` along the unipotent radical
`iU : U → P` of `P`, for a lift `ι_U` of the image of `U(𝔸)` in `G(𝔸)` to the covering: the
constant term `coverSubgroupConstantTerm` along `iU ≫ p`, with the restriction of `ι_U` to the
adelic points of the image of `iU ≫ p` and the Haar measure normalized by
`vol(U(F) \ U(𝔸)) = 1`. -/
def coverParabolicConstantTerm (iU : U ⟶ P) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (jU : parabolicUnipotentImage F p iU →* E) (f : E → ℂ) : E → ℂ :=
  haveI : IsClosedImmersion (iU ≫ p).hom.hom.left :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  haveI : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
  coverSubgroupConstantTerm (iU ≫ p)
    (jU.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F p iU))) f

end ConstantTerm

/-- Detection by the constant term along `P` for split torus Eisenstein series on finite central
coverings (Mœglin–Waldspurger I.3.4, with II.1.7 and IV.1.9 (b), (d)). Take the data of
`CoverTorusConstantTermCriterionStatement`: a parabolic `P` with split torus Levi of a connected
reductive group, a finite central covering `π : E → G(𝔸)` with rational lift `σ` and unipotent
lift `ι_U`, a maximal compact `K` with `G(𝔸) = P(𝔸) K`, a closed matrix embedding with
archimedean calculus data, a split torus inducing character `χ` and a compact-finite section
`φ`. Let `Ec` be a continuation of the Eisenstein series of `φ` with domain of holomorphy `Dc`
(`IsCoverMeromorphicContinuationOn`). In linear coordinates `e : ℂⁿ ≃ X^*(P) ⊗ ℂ`, let `W` be
open, `q` holomorphic on `W` and `Gr` a family with `s ↦ Gr s x` holomorphic on `W` for every
`x`, such that `q(s) Ec(e s)(x) = Gr s x` for `s ∈ W` with `e s ∈ Dc`. Then for every `s ∈ W`,
direction `v` and coefficients `b`, if the constant term along `P`
(`coverParabolicConstantTerm`) of the combination `∑_{i < m} b_i ∂ⁱ_v Gr(s)` of line jets
(`lineJet`) vanishes, the combination vanishes. -/
def CoverTorusConstantTermDetectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → ∀ hU : LeviSubgroup.IsGeometricUnipotentRadical iU,
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
    ∀ φ ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
    ∀ (Ec : ComplexCharacterParameter F P → E → ℂ) (Dc : Set (ComplexCharacterParameter F P)),
      IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
        (eisensteinSeries hK π σ φ) Ec Dc →
    ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (W : Set (Fin n → ℂ))
      (q : (Fin n → ℂ) → ℂ) (Gr : (Fin n → ℂ) → E → ℂ),
      IsOpen W → DifferentiableOn ℂ q W → (∀ x, DifferentiableOn ℂ (fun s => Gr s x) W) →
      (∀ s ∈ W, e s ∈ Dc → ∀ x, q s * Ec (e s) x = Gr s x) →
    ∀ s ∈ W, ∀ (v : Fin n → ℂ) (m : ℕ) (b : ℕ → ℂ),
      coverParabolicConstantTerm iU hU jU
          (fun x => ∑ i ∈ Finset.range m, b i * lineJet Gr s v i x) = 0 →
        ∀ x, ∑ i ∈ Finset.range m, b i * lineJet Gr s v i x = 0

end Langlands.Covering.CentralCover
