import Langlands.Global.IntertwiningDifference.Family
import Langlands.Global.IntertwiningDifference.Torus
import Langlands.Global.IntertwiningDifference.ExponentPolynomial
import Langlands.Global.IntertwiningDifference.ConstantTermInvariance
import Langlands.Global.AdelicConstantTermSplitFinitenessStatement
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # The difference operator annihilating one summand of the constant-term formula -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {i : T.toGrp ⟶ G} {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffineHom G.X.hom] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion (iV ≫ q).hom.hom.left] in
/-- Let `l : M → P` be a rational Levi subgroup and `iU` a geometric unipotent radical. The
constant term of a continuous function left invariant under `U(𝔸)M(F)` along the radical `U'` of a
summand is continuous and left invariant under the image of `U'(𝔸)`. -/
theorem ConstantTermSummand.constantTerm_properties (S : ConstantTermSummand p iU q iV l' i K)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {φ : AdelicGroupPoints F G → ℂ} (hφinv : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F p iU l) φ) (hφc : Continuous φ) :
    Continuous (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) ∧
      IsLeftInvariantUnder F G (parabolicUnipotentImage F (S.f ≫ p) S.iU')
        (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) := by
  have hR : ∀ (q₀ : RationalGroupPoints F S.U') x,
      φ (map F S.U' G (S.iU' ≫ S.f ≫ p) (rational F S.U' q₀) * x) = φ x := by
    intro q₀ x
    have h := map_rational_mem_parabolicQuotientSubgroup (p := p) hl hU
      (S.U'.affinePointsTarget (S.iU' ≫ S.f) (CommAlgCat.of F F) q₀)
    have heq : map F P G p (rational F P (S.U'.affinePointsTarget (S.iU' ≫ S.f)
        (CommAlgCat.of F F) q₀)) = map F S.U' G (S.iU' ≫ S.f ≫ p) (rational F S.U' q₀) := by
      rw [← Category.assoc, map_comp_apply_of_hom]
      exact congrArg (map F P G p) (DFunLike.congr_fun (rational_naturality F S.U' _) q₀)
    rw [← heq]
    exact hφinv _ h x
  have hrad := S.radicalU.1
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
      (SubgroupFunctor.range (S.iU' ≫ S.f ≫ p))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F _ hrad.smooth
      hrad.connectedSpace hrad.isUnipotent
  refine ⟨continuous_subgroupConstantTerm_of_unipotentInvariant (S.iU' ≫ S.f ≫ p)
    hrad.smooth hrad.connectedSpace hrad.isUnipotent φ hφc hR, ?_⟩
  rintro _ ⟨u, rfl⟩ g
  exact subgroupConstantTerm_mul_of_mem (S.iU' ≫ S.f ≫ p) φ hR ⟨u, rfl⟩ g

/-- Assume `ConstantTermSplitComponentFinitenessStatement`. One summand `w` of the constant-term
formula, multiplied by a function `χ` with `χ(tᵏ g) = hᵏ χ(g)`, `h ≠ 0`, for a point `t = i(τt)`
with `τt` in the intrinsic positive subgroup of `T` and `t` commuting with the image of `M'(𝔸)`,
is annihilated by `∏_{r ∈ roots D} (T_t - κ x^λ h r)`. Here `x = l₁(c(τ'(τt)))`, a point of `P'`
with image `w⁻¹ t w` in `G(𝔸)`; `D ≠ 0` with `D(0) ≠ 0` annihilates the constant term of `φ` along
the radical of `P'` under translation by the image of `x`; and `κ ≠ 0`. The setting is: `G`
connected reductive with a closed matrix representation, `i` a maximal split torus, `P` parabolic
with rational Levi `M` and geometric unipotent radical `U`, `M' × V → Q` an isomorphism with the
image of `V` normal, `K` maximal compact, and `φ` automorphic on `U(𝔸)M(F) \ G(𝔸)`. The
annihilation holds at every parameter of `P'` at which the integrands of the summand are
integrable and its series is summable at every point. -/
theorem ConstantTermSummand.exists_annihilation
    (hExp : ConstantTermSplitComponentFinitenessStatement.{u})
    (S : ConstantTermSummand p iU q iV l' i K) (hG : IsConnectedReductive G)
    (hP : IsParabolicSubgroup p) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hl : IsRationalLeviSubgroup l) (hi : IsMaximalSplitTorus i)
    (hmulQ : IsIso (subgroupMultiplication l' iV)) (hVQ : (SubgroupFunctor.range iV).IsNormal)
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    {τt : AdelicGroupPoints F T.toGrp} (hτt : τt ∈ PositiveRealTorus.intrinsicSubgroup F T)
    (hcent : ∀ m' : AdelicGroupPoints F M',
      map F T.toGrp G i τt * map F M' G (l' ≫ q) m' =
        map F M' G (l' ≫ q) m' * map F T.toGrp G i τt) :
    ∃ (D : ℂ[X]) (κ : ℂ), D ≠ 0 ∧ D.eval 0 ≠ 0 ∧ κ ≠ 0 ∧
      ∀ (lam : ComplexCharacterParameter F S.P') (χ : AdelicGroupPoints F G → ℂ) (h : ℂ),
        h ≠ 0 → (∀ (k : ℕ) g, χ ((map F T.toGrp G i τt) ^ k * g) = h ^ k * χ g) →
        (∀ g, Integrable (S.iwasawa.intertwiningIntegrand S.iU' (S.iV' ≫ S.g' ≫ q) S.w
          (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) lam g)
          (intertwiningMeasure F (S.f ≫ p) S.iU' (S.iV' ≫ S.g' ≫ q)
            (innerAdelicPoint F G S.w))) →
        (∀ g, Summable fun c : RelativeRationalCosets F (S.g' ≫ q) q =>
          S.iwasawa.intertwiningIntegral S.iU' (S.iV' ≫ S.g' ≫ q) S.w
            (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) lam
            (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)) →
        aeval (leftTranslationEnd (map F T.toGrp G i τt))
            (D.roots.map fun r => X - C (κ * parameterPower F S.P' lam
              (map F S.M₁ S.P' S.l₁ (map F S.M₁' S.M₁ S.c (map F T.toGrp S.M₁' S.τ' τt))) *
                h * r)).prod
            (fun g => χ g * ∑' c : RelativeRationalCosets F (S.g' ≫ q) q,
              S.iwasawa.intertwiningIntegral S.iU' (S.iV' ≫ S.g' ≫ q) S.w
                (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) lam
                (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)) = 0 := by
  set t := map F T.toGrp G i τt with ht
  set m := map F T.toGrp S.M₁' S.τ' τt with hm
  set x := map F S.M₁ S.P' S.l₁ (map F S.M₁' S.M₁ S.c m) with hx
  -- the target Levi point of `Q_w` over `t`
  have htm : map F S.Q' G (S.g' ≫ q) (map F S.M₁' S.Q' S.l₁' m) = t := by
    have hc := congrArg (fun f : T.toGrp ⟶ G => f.hom.hom) S.τ'_comp
    simp only [Grp.comp_hom_hom] at hc
    simp only [hm, ht, map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom,
      Category.assoc]
    rw [hc]
  -- the same point in `M'`
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : AdelicGroupPoints F M', map F Q G q (map F M' Q l' m₀) = t := by
    have hmem : t ∈ AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (S.l₁' ≫ S.g' ≫ q)) := by
      rw [← htm, map_comp_apply_of_hom, ← map_comp_apply_of_hom]
      exact ⟨m, rfl⟩
    obtain ⟨m₀, hm₀⟩ := S.levi_le _ hmem
    refine ⟨m₀, ?_⟩
    have h' : map F M' G (l' ≫ q) m₀ = t := hm₀
    exact (map_comp_apply_of_hom (p := q) l' m₀).symm.trans h'
  -- `x = w⁻¹ t w` is a positive torus point commuting with the Levi of `P_w`
  have hxG : map F S.P' G (S.f ≫ p) x = (innerAdelicPoint F G S.w)⁻¹ * t *
      innerAdelicPoint F G S.w := by
    rw [hx, ← htm, map_comp_apply_of_hom (p := q) S.g']
    exact S.weyl.adelic_comp_eq m
  have hpos : map F S.P' G (S.f ≫ p) x ∈ PositiveRealTorus.imageSubgroup F T G i := by
    have hninv : S.w⁻¹ ∈ normalizerPoints i := inv_mem S.normalizing
    obtain ⟨σ, hσ⟩ := hninv
    have h := conj_mem_imageSubgroup_of_isNormalizingPoint hσ (x := t) ⟨τt, hτt, rfl⟩
    rw [hxG]
    have hW : innerAdelicPoint F G S.w⁻¹ = (innerAdelicPoint F G S.w)⁻¹ :=
      G.constantPoint_inv _ _
    rwa [hW, inv_inv] at h
  have hcen : map F S.P' G (S.f ≫ p) x ∈ Subgroup.centralizer
      (Set.range (map F S.M₁ G (S.l₁ ≫ S.f ≫ p))) := by
    rw [hxG]
    refine conj_mem_centralizer_of_isWeylConjugation S.weyl fun m' => ?_
    obtain ⟨m₁, hm₁⟩ := S.levi_le _ (show map F S.M₁' G (S.l₁' ≫ S.g' ≫ q) m' ∈
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (S.l₁' ≫ S.g' ≫ q)) from
        ⟨m', rfl⟩)
    change map F M' G (l' ≫ q) m₁ = _ at hm₁
    rw [← hm₁]
    exact hcent m₁
  -- the finiteness of the constant term gives the annihilating polynomial
  have hfin := hExp F G P M U S.P' S.M₁ S.U' T p iU l (S.f ≫ p) S.iU' S.l₁ i S.τ hG hP hU hl
    S.parabolicP S.radicalU S.levi hi S.τ_comp (SubgroupFunctor.range_comp_le S.f p) K hmax
    S.iwasawa rho hsmooth hcalc φ hrho hφ
  obtain ⟨D, hD0, hDe, hD⟩ := exists_aeval_eq_zero_eval_zero_ne_zero_of_finiteDimensional hfin
    (x := map F S.P' G (S.f ≫ p) x) ⟨hpos, hcen⟩
  rw [← isTranslationPolynomialSolution_iff] at hD
  -- the summand
  obtain ⟨hψc, hψ⟩ := S.constantTerm_properties hl hU hφ.1 hφ.2.1.1
  have hrad := S.radicalV.1
  have hVV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) ≤
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (S.iV' ≫ S.g' ≫ q)) :=
    fun y hy => S.radical_le _ hy
  have hcent₀ : ∀ y : AdelicGroupPoints F M',
      map F Q G q (map F M' Q l' m₀) * map F Q G q (map F M' Q l' y) =
        map F Q G q (map F M' Q l' y) * map F Q G q (map F M' Q l' m₀) := by
    intro y
    rw [hm₀, ← map_comp_apply_of_hom]
    exact hcent y
  obtain ⟨κ, hκ, hT⟩ := exists_aeval_term_eq_zero hmulQ hVQ S.weyl S.radicalU.1.isNormal
    hrad.isNormal (inferInstance : IsClosedImmersion (S.iU' ≫ S.f ≫ p).hom.hom.left) hrad.smooth hrad.connectedSpace hrad.isUnipotent
    S.radicalU.1.isUnipotent hVV m m₀ (htm.trans hm₀.symm) hcent₀
  refine ⟨D, κ, hD0, hDe, hκ, fun lam χ h hh hχ hint hsum => ?_⟩
  have := hT K S.iwasawa (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) hψc hψ D hD0 hD lam χ h
    hh (by rw [hm₀]; exact hχ) hint hsum
  rwa [hm₀] at this

end Langlands.Global
