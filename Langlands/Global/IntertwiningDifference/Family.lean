import Langlands.Global.AdelicEisensteinConstantTermStatement
import Langlands.Global.IntertwiningDifference.TermAnnihilation

/-! # Summands of the constant-term formula with Levi and torus data -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

/-- The data of one summand `w` of the constant-term formula (6.17) along `Q` of an Eisenstein
series induced from `P`, for homomorphisms `iU : U → P`, `iV : V → Q` and `l' : M' → Q`:
parabolics `P' → P` and `Q' → Q` with geometric unipotent
radicals forming a geometric-lemma datum for `w` (the groups `P_w`, `Q_w`), a rational Levi
subgroup `l₁ : M₁ → P'` and a homomorphism `l₁' : M₁' → Q'` with a Weyl conjugation `(w, c)`
between them, the Iwasawa property of `K` for `P'`, and factorizations of `i : T → G` through
`M₁` and `M₁'`. The representative lies in `normalizerPoints i`, the image of `V` lies in that of
`V'`, and the image of `M₁'` lies in that of `M'`. -/
structure ConstantTermSummand {F : Type u} [Field F] [NumberField F]
    {G P U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (p : P ⟶ G) (iU : U ⟶ P) (q : Q ⟶ G) (iV : V ⟶ Q) (l' : M' ⟶ Q) (i : T.toGrp ⟶ G)
    (K : Subgroup (AdelicGroupPoints F G)) where
  w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X
  P' : GroupScheme (Spec (CommRingCat.of F))
  U' : GroupScheme (Spec (CommRingCat.of F))
  Q' : GroupScheme (Spec (CommRingCat.of F))
  V' : GroupScheme (Spec (CommRingCat.of F))
  M₁ : GroupScheme (Spec (CommRingCat.of F))
  M₁' : GroupScheme (Spec (CommRingCat.of F))
  f : P' ⟶ P
  iU' : U' ⟶ P'
  g' : Q' ⟶ Q
  iV' : V' ⟶ Q'
  l₁ : M₁ ⟶ P'
  l₁' : M₁' ⟶ Q'
  c : M₁' ⟶ M₁
  τ : T.toGrp ⟶ M₁
  τ' : T.toGrp ⟶ M₁'
  affineP' : IsAffine P'.X.left
  affineU' : IsAffine U'.X.left
  affineV' : IsAffine V'.X.left
  affineHomV' : IsAffineHom V'.X.hom
  finiteTypeV' : LocallyOfFiniteType V'.X.hom
  closedP : IsClosedImmersion (f ≫ p).hom.hom.left
  closedU : IsClosedImmersion (iU' ≫ f ≫ p).hom.hom.left
  closedV : IsClosedImmersion (iV' ≫ g' ≫ q).hom.hom.left
  parabolicP : IsParabolicSubgroup (f ≫ p)
  radicalU : LeviSubgroup.IsGeometricUnipotentRadical iU'
  parabolicQ : IsParabolicSubgroup (g' ≫ q)
  radicalV : LeviSubgroup.IsGeometricUnipotentRadical iV'
  datum : IsGeometricLemmaDatum p iU q iV f g' w
  iwasawa : IsIwasawaCompact (f ≫ p) K
  levi : IsRationalLeviSubgroup l₁
  weyl : IsWeylConjugation (f ≫ p) l₁ (g' ≫ q) l₁' w c
  τ_comp : τ ≫ l₁ ≫ f ≫ p = i
  τ'_comp : τ' ≫ l₁' ≫ g' ≫ q = i
  normalizing : w ∈ normalizerPoints i
  radical_le : SubgroupFunctor.range (iV ≫ q) ≤ SubgroupFunctor.range (iV' ≫ g' ≫ q)
  levi_le : SubgroupFunctor.range (l₁' ≫ g' ≫ q) ≤ SubgroupFunctor.range (l' ≫ q)

attribute [instance] ConstantTermSummand.affineP' ConstantTermSummand.affineU'
  ConstantTermSummand.affineV' ConstantTermSummand.affineHomV' ConstantTermSummand.finiteTypeV'
  ConstantTermSummand.closedP ConstantTermSummand.closedU ConstantTermSummand.closedV

section Formula

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {i : T.toGrp ⟶ G} {K : Subgroup (AdelicGroupPoints F G)}

/-- The constant-term formula (6.17) for a finite family of summands whose representatives are
representatives of `Q(F) \ G(F) / P(F)`, assuming `EisensteinConstantTermStatement` and in its
setting: `G` connected reductive with a closed matrix representation, `P` with a root presentation
and geometric unipotent radical `U`, `Q` parabolic with geometric unipotent radical `V`, `K`
maximal compact with Iwasawa coverage for `P`, and `φ` automorphic on `U(𝔸) M(F) \ G(𝔸)`. Above a
regularity threshold the intertwining integrands of the constant terms of `φ` at the restricted
parameters are integrable, the sums over `Q_w(F) \ Q(F)` are summable, and the constant term of
`E(φ, λ)` along `V` is the sum over the family of these sums. -/
theorem exists_constantTerm_eq_sum_summands (hCT : EisensteinConstantTermStatement.{u})
    {I : Type u} [Fintype I] (S : I → ConstantTermSummand p iU q iV l' i K)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hrep : IsDoubleCosetRepresentatives F q p fun j => (S j).w)
    (hK : IsIwasawaCompact p K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ)
    (hmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ) :
    ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R lam →
      ∀ g : AdelicGroupPoints F G,
        (∀ (j : I) (c : RelativeRationalCosets F ((S j).g' ≫ q) q),
          Integrable
            ((S j).iwasawa.intertwiningIntegrand (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q) (S j).w
              (subgroupConstantTerm F ((S j).iU' ≫ (S j).f ≫ p) φ)
              (parameterRestrict (S j).f lam)
              (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g))
            (intertwiningMeasure F ((S j).f ≫ p) (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q)
              (innerAdelicPoint F G (S j).w))) ∧
        (∀ j : I, Summable fun c : RelativeRationalCosets F ((S j).g' ≫ q) q =>
          (S j).iwasawa.intertwiningIntegral (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q) (S j).w
            (subgroupConstantTerm F ((S j).iU' ≫ (S j).f ≫ p) φ) (parameterRestrict (S j).f lam)
            (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)) ∧
        subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries φ lam) g =
          ∑ j : I, ∑' c : RelativeRationalCosets F ((S j).g' ≫ q) q,
            (S j).iwasawa.intertwiningIntegral (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q) (S j).w
              (subgroupConstantTerm F ((S j).iU' ≫ (S j).f ≫ p) φ)
              (parameterRestrict (S j).f lam)
              (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g) :=
  hCT F G P M U Q V A p iU l a r hA hT q iV I (fun j => (S j).w) (fun j => (S j).P')
    (fun j => (S j).U') (fun j => (S j).Q') (fun j => (S j).V') (fun j => (S j).f)
    (fun j => (S j).iU') (fun j => (S j).g') (fun j => (S j).iV') hG hU hQ hV hrep
    (fun j => (S j).parabolicP) (fun j => (S j).radicalU) (fun j => (S j).parabolicQ)
    (fun j => (S j).radicalV) (fun j => (S j).datum) K hK (fun j => (S j).iwasawa) rho hsmooth
    hcalc φ hmax hrho hφ

end Formula

end Langlands.Global
