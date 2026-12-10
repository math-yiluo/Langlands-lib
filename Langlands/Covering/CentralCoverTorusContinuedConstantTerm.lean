import Langlands.Covering.CentralCoverTorusConstantTermDetection

/-! # The continued constant term along `P` of torus Eisenstein series on coverings

For split torus inducing data on a finite central covering, the constant term along the
unipotent radical of `P` of the continued Eisenstein series of a compact-finite section is the
sum, over a set of representatives of the Weyl group, of the continued intertwining operators
multiplied by the height characters of the conjugate parameters
(`CoverTorusContinuedConstantTermStatement`; Mœglin–Waldspurger II.1.7 (i) and IV.1.9 (c)).
The statement is not proved here.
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

/-- The continued constant term along `P` of split torus Eisenstein series on finite central
coverings (Mœglin–Waldspurger II.1.7 (i) and IV.1.9 (c)). Take the data of
`CoverTorusConstantTermCriterionStatement` up to the compact-finite section `φ`. There are a
projection `π' : P → M` splitting the Levi subgroup `l : M → P`, with `M ⋉ U ≅ P`
(`subgroupMultiplication`), and finitely many Weyl conjugations `(w_i, c_i)` of `P` to itself
(`IsWeylConjugation p l p l`), each with the conjugate inducing data `(H_i, χ_i)` of `(H, χ)` by
`x_i = σ(w_i)`: `H_i = x_i H x_i⁻¹`, `χ_i(x_i h x_i⁻¹) = χ(h)`, and `(H_i, χ_i)` is again a split
torus inducing character. For these, the following holds for every continuation `Ec` of the
Eisenstein series of `φ`, with domain of holomorphy `Dc`, and all continuations `Mc_i` of the
intertwining operators `M(w_i, λ)φ` (`intertwiningOperator`, target `P`, lift `ι_U`), with
domains of holomorphy `DM_i`: at every `λ ∈ Dc` lying in every `DM_i`,
`(Ec λ)_P(x) = ∑_i m_P(π x)^{w_i λ} Mc_i(λ)(x)`, with `w_i λ = weylParameter l c_i π' λ` and
`m_P(·)^μ = hK.heightPower μ`. The constant term along `P` is `coverParabolicConstantTerm`. -/
def CoverTorusContinuedConstantTermStatement : Prop :=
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
      haveI : IsClosedImmersion (iU ≫ p).hom.hom.left :=
        hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
      haveI : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
      ∃ (k : ℕ) (π' : P ⟶ M) (w : Fin k → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
        (c : Fin k → (M ⟶ M)) (H' : Fin k → Subgroup E) (χ' : ∀ i, H' i →* ℂˣ),
        IsIso (subgroupMultiplication l iU) ∧ l ≫ π' = 𝟙 M ∧
        (∀ i, IsWeylConjugation p l p l (w i) (c i)) ∧
        (∀ i, IsCoverTorusInducingCharacter π p l σ (H' i) (χ' i)) ∧
        (∀ i, H' i = H.map (MulAut.conj (σ (rationalInnerPoint F G (w i)))).toMonoidHom) ∧
        (∀ i (h : H) (h' : H' i), (h' : E) = σ (rationalInnerPoint F G (w i)) * h *
          (σ (rationalInnerPoint F G (w i)))⁻¹ → χ' i h' = χ h) ∧
        ∀ (Ec : ComplexCharacterParameter F P → E → ℂ)
          (Dc : Set (ComplexCharacterParameter F P)),
          IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
            (eisensteinSeries hK π σ φ) Ec Dc →
        ∀ (Mc : Fin k → ComplexCharacterParameter F P → E → ℂ)
          (DM : Fin k → Set (ComplexCharacterParameter F P)),
          (∀ i, IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
            (intertwiningOperator hK hK π σ iU l iU jU (c i) π' (w i) φ) (Mc i) (DM i)) →
        ∀ lam ∈ Dc, (∀ i, lam ∈ DM i) → ∀ x : E,
          coverParabolicConstantTerm iU hU jU (Ec lam) x =
            ∑ i, hK.heightPower (weylParameter l (c i) π' lam) (π x) * Mc i lam x

end Langlands.Covering.CentralCover
