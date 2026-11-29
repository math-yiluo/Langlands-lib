import Langlands.Global.IntertwiningDifference.Family
import Langlands.Global.IntertwiningDifference.IdentityDatum
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.Global.IntertwiningDifference.IdentityTerm
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # The summand of a Weyl element `w ∈ W(P, Q)` in the constant-term formula -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {i : T.toGrp ⟶ G} {K : Subgroup (AdelicGroupPoints F G)}

/-- The summand of a Weyl conjugation `(w, c)` from `(P, M)` to `(Q, M')` with `P_w = P` and
`Q_w = Q`. Here `P` and `Q` are parabolic with geometric unipotent radicals `U` and `V`, `l` is a
rational Levi subgroup of `P`, `M' × V → Q` is an isomorphism, `w` lies in `normalizerPoints i`
for a homomorphism `i : T → G` that factors through `M` and `M'`, and `K` has Iwasawa coverage for
`P`. -/
def ConstantTermSummand.ofWeylConjugation
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hP : IsParabolicSubgroup p) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hl : IsRationalLeviSubgroup l) (hQ : IsParabolicSubgroup q)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hmulQ : IsIso (subgroupMultiplication l' iV)) (hW : IsWeylConjugation p l q l' w c)
    (hn : w ∈ normalizerPoints i) (hK : IsIwasawaCompact p K)
    (τ : T.toGrp ⟶ M) (hτ : τ ≫ l ≫ p = i) (τ' : T.toGrp ⟶ M') (hτ' : τ' ≫ l' ≫ q = i) :
    ConstantTermSummand p iU q iV l' i K where
  w := w
  P' := P
  U' := U
  Q' := Q
  V' := V
  M₁ := M
  M₁' := M'
  f := 𝟙 P
  iU' := iU
  g' := 𝟙 Q
  iV' := iV
  l₁ := l
  l₁' := l'
  c := c
  τ := τ
  τ' := τ'
  affineP' := inferInstance
  affineU' := by
    have : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
    exact isAffine_of_isAffineHom iU.hom.hom.left
  affineV' := inferInstance
  affineHomV' := IsClosedSubgroup.isAffineHom
    (show IsClosedSubgroup (iV ≫ q) from (inferInstance : IsClosedImmersion _))
  finiteTypeV' := IsClosedSubgroup.locallyOfFiniteType
    (show IsClosedSubgroup (iV ≫ q) from (inferInstance : IsClosedImmersion _))
  closedP := by rw [Category.id_comp]; infer_instance
  closedU := by
    rw [Category.id_comp]
    have : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
    rw [Grp.comp_hom_hom]
    exact IsClosedImmersion.comp _ _
  closedV := by rw [Category.id_comp]; infer_instance
  parabolicP := by rw [Category.id_comp]; exact hP
  radicalU := hU
  parabolicQ := by rw [Category.id_comp]; exact hQ
  radicalV := hV
  datum := hW.isGeometricLemmaDatum_id hl hU hmulQ
  iwasawa := by rw [Category.id_comp]; exact hK
  levi := hl
  weyl := by rw [Category.id_comp, Category.id_comp]; exact hW
  τ_comp := by rw [Category.id_comp]; exact hτ
  τ'_comp := by rw [Category.id_comp]; exact hτ'
  normalizing := hn
  radical_le := by rw [Category.id_comp]
  levi_le := by rw [Category.id_comp]

omit [IsAffineHom G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion (iV ≫ q).hom.hom.left] in
/-- The normalized constant term of a function that is already left invariant under the adelic
points of a closed subgroup with compact rational quotient is the function itself. -/
theorem subgroupConstantTerm_eq_self {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j))]
    {f : AdelicGroupPoints F G → ℂ}
    (hf : ∀ v ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j), ∀ g,
      f (v * g) = f g) :
    subgroupConstantTerm F j f = f := by
  funext g
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : MeasureTheory.IsProbabilityMeasure
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G
        (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  unfold subgroupConstantTerm
  simp_rw [hf _ (Subtype.prop _)]
  simp

/-- For the data of `ConstantTermSummand.ofWeylConjugation` and `φ` left invariant under
`U(𝔸)M(F)`, the term of that summand in the constant-term formula is the intertwining integral
`∫ φ_λ(w⁻¹ v g) dv`. The normalized constant term along the compact unipotent quotient
`U(F) \ U(𝔸)` gives back `φ`, the coset space `Q(F) \ Q(F)` is a point, and the integral is left
invariant under `Q(F)`. -/
theorem ConstantTermSummand.ofWeylConjugation_term_eq
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hP : IsParabolicSubgroup p) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hl : IsRationalLeviSubgroup l) (hQ : IsParabolicSubgroup q)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hmulQ : IsIso (subgroupMultiplication l' iV)) (hW : IsWeylConjugation p l q l' w c)
    (hn : w ∈ normalizerPoints i) (hK : IsIwasawaCompact p K)
    (τ : T.toGrp ⟶ M) (hτ : τ ≫ l ≫ p = i) (τ' : T.toGrp ⟶ M') (hτ' : τ' ≫ l' ≫ q = i)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (lam : ComplexCharacterParameter F P) (g : AdelicGroupPoints F G) :
    let S := ConstantTermSummand.ofWeylConjugation hP hU hl hQ hV hmulQ hW hn hK τ hτ τ' hτ'
    ∑' c : RelativeRationalCosets F (S.g' ≫ q) q,
      S.iwasawa.intertwiningIntegral S.iU' (S.iV' ≫ S.g' ≫ q) S.w
        (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) (parameterRestrict S.f lam)
        (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g) =
      hK.intertwiningIntegral iU (iV ≫ q) w φ lam g := by
  intro S
  have : IsAffine U.X.left := S.affineU'
  have : IsClosedImmersion (iU ≫ p).hom.hom.left := by
    have h := S.closedU
    change IsClosedImmersion (iU ≫ 𝟙 P ≫ p).hom.hom.left at h
    rwa [Category.id_comp] at h
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
      (SubgroupFunctor.range (iU ≫ p))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F _ hU.1.smooth
      hU.1.connectedSpace hU.1.isUnipotent
  have hCT : subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ = φ := by
    have h := subgroupConstantTerm_eq_self (iU ≫ p) (f := φ) (fun v hv g => by
      obtain ⟨u, rfl⟩ := hv
      exact hφ _ (Subgroup.mem_sup_left ⟨u, rfl⟩) g)
    funext y
    rw [subgroupConstantTerm_eq_of_range_eq (S.iU' ≫ S.f ≫ p) (iU ≫ p)
      (by change SubgroupFunctor.range (iU ≫ 𝟙 P ≫ p) = _; rw [Category.id_comp]) φ y, h]
  have hTw : S.iwasawa.parameterTwist φ (parameterRestrict S.f lam) = hK.parameterTwist φ lam :=
    (hK.parameterTwist_restrict_of_comp_eq S.iwasawa (𝟙 P) rfl φ lam).symm
  have hI : ∀ y, S.iwasawa.intertwiningIntegral S.iU' (S.iV' ≫ S.g' ≫ q) S.w
      (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) (parameterRestrict S.f lam) y =
      hK.intertwiningIntegral iU (iV ≫ q) w φ lam y := by
    intro y
    rw [hCT]
    exact S.iwasawa.intertwiningIntegral_eq_of_range_eq_of_twist hK S.iU' iU
      (S.iV' ≫ S.g' ≫ q) (iV ≫ q)
      (by change SubgroupFunctor.range (iU ≫ 𝟙 P ≫ p) = _; rw [Category.id_comp])
      (by change SubgroupFunctor.range (iV ≫ 𝟙 Q ≫ q) = _; rw [Category.id_comp])
      w φ _ lam hTw y
  simp_rw [hI]
  have hsub : Subsingleton (RelativeRationalCosets F (S.g' ≫ q) q) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    rw [Subgroup.mem_subgroupOf]
    change (_ : AdelicGroupPoints F G) ∈ rationalImage F (𝟙 Q ≫ q)
    rw [Category.id_comp]
    exact Subtype.prop _
  let c₀ : RelativeRationalCosets F (S.g' ≫ q) q := Quotient.mk _ 1
  rw [tsum_eq_single c₀ (fun b hb => absurd (Subsingleton.elim b c₀) hb)]
  exact hK.intertwiningIntegral_rational_mul hl hU hV hmulQ hW hφ lam
    (Quotient.out c₀).property g

end Langlands.Global
