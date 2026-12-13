import Langlands.Covering.CentralCoverConstantTermSplitFiniteness
import Langlands.Covering.CentralCoverEisensteinConstantTerm
import Langlands.Covering.CentralCoverUnipotentLift
import Langlands.Global.IntertwiningDifference.StandardCase

/-! # Translation polynomials for regular covering constant terms -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint AdelicDifferentialCommutator)
open CategoryTheory.CartesianMonoidalCategory (toUnit comp_toUnit_assoc)

section Summands

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  {i : T.toGrp ⟶ G} {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}

/-- In the untwisted summand, each root is a nonzero constant multiplied by the
parameter power of the source torus point. Use the trivial map between the
Levis to specialize the twisted summand identity. -/
theorem _root_.Langlands.Global.ConstantTermSummand.cover_exists_untwisted_annihilator
    (S : ConstantTermSummand p iU q iV l' i K)
    (hG : IsConnectedReductive G) (hP : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hi : IsMaximalSplitTorus i) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ _ jU)
    {jU' : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (S.iU' ≫ S.f ≫ p)) →* E}
    {jV' : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (S.iV' ≫ S.g' ≫ q)) →* E}
    (hjU' : IsUnipotentLift π σ _ jU') (hjV' : IsUnipotentLift π σ _ jV')
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    (φ : E → ℂ) (hφ : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    {t : AdelicGroupPoints F T.toGrp} (ht : t ∈ PositiveRealTorus.intrinsicSubgroup F T)
    {b : E} (hb : π b = map F T.toGrp G i t)
    (hcent : ∀ (m' : AdelicGroupPoints F M') (g : E),
      π g = map F M' G (l' ≫ q) m' → Commute b g)
    (hK' : IsIwasawaCompact q K) (pr : Q ⟶ M') (hpr : l' ≫ pr = 𝟙 M')
    (τ' : T.toGrp ⟶ M') (hτ' : τ' ≫ l' ≫ q = i) :
    ∃ (D : ℂ[X]) (κ : ℂ), D.eval 0 ≠ 0 ∧ κ ≠ 0 ∧
      ∀ lam : ComplexCharacterParameter F P,
      (∀ e, Integrable (intertwiningIntegrand S.iwasawa π σ S.iU' (S.iV' ≫ S.g' ≫ q) jV' S.w
        (coverSubgroupConstantTerm (S.iU' ≫ S.f ≫ p) jU' φ) (parameterRestrict S.f lam) e)
        (intertwiningMeasure F (S.f ≫ p) S.iU' (S.iV' ≫ S.g' ≫ q) (innerAdelicPoint F G S.w))) →
      (∀ e, Summable fun a : RelativeRationalCosets F (S.g' ≫ q) q =>
        intertwiningIntegral S.iwasawa π σ S.iU' (S.iV' ≫ S.g' ≫ q) jV' S.w
          (coverSubgroupConstantTerm (S.iU' ≫ S.f ≫ p) jU' φ) (parameterRestrict S.f lam)
          (rationalImageLift q σ a.out * e)) →
      aeval (leftTranslationEnd b) (D.roots.map fun z =>
        X - C (κ * parameterPower F P lam (S.torusPoint t) * z)).prod
        (S.coverTerm π σ jU' jV' φ lam) = 0 := by
  let c : M' ⟶ M := Grp.homMk (toUnit M'.X ≫ η[M.X])
  have hc (m : AdelicGroupPoints F M') : map F M' M c m = 1 := by
    change m ≫ (toUnit M'.X ≫ η[M.X]) = _
    rw [comp_toUnit_assoc, Hom.one_def]
  have hch (lam : ComplexCharacterParameter F P) (x : AdelicGroupPoints F Q) :
      parameterPower F Q (weylParameter l c pr (-lam)) x = 1 := by
    rw [weylParameter_power, map_comp_apply_of_hom, map_comp_apply_of_hom, hc, map_one]
    simp [parameterPower, complexParameterPairing]
  have hheight (lam : ComplexCharacterParameter F P) (e : E) :
      hK'.heightPower (-weylParameter l c pr lam) (π e) = 1 := by
    obtain ⟨x, k, hk, hx⟩ := hK'.exists_eq (π e)
    rw [IsIwasawaCompact.heightPower, hK'.height_eq hk hx, ← map_neg]
    exact hch lam x
  obtain ⟨D, κ, _, hD, hκ, hAnn⟩ :=
    S.cover_exists_annihilation_exp coverConstantTermSplitComponentFiniteness hG hP hU hl hi hV
      hmulQ hπ hσ hjU hjU' hjV' hmax rho hsmooth hcalc hrho φ hφ ht hb hcent hK' c pr hpr τ' hτ'
  refine ⟨D, κ, hD, hκ, fun lam hint hsum => ?_⟩
  simpa only [hc, map_one, characterLog_one, sub_zero, hheight, one_mul,
    parameterPower, complexParameterEval_apply] using hAnn lam hint hsum

variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ M} [IsClosedImmersion (iV ≫ q).hom.hom.left]

/-- A finite family of inducing functions has a common annihilating polynomial
for their regular constant terms along a fixed lifted positive split direction.
The roots are nonvanishing and entire in any linear parameter coordinates. -/
def CoverRegularConstantTermPolynomialStatement
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hK : IsIwasawaCompact p K)
    (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E)
    (b : E) {Ix : Type w} [Fintype Ix] (φ : Ix → E → ℂ) : Prop :=
  have := ‹IsAffine P.X.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine Q.X.left›;
  have := ‹IsAffine V.X.left›;
  have := ‹IsClosedImmersion q.hom.hom.left›;
  have := ‹IsTopologicalGroup E›;
  have := ‹IsClosedImmersion (iV ≫ q).hom.hom.left›;
  ∃ (R : ℝ) (k : ℕ) (root : Fin k → ComplexCharacterParameter F P → ℂ),
    (∀ m lam, root m lam ≠ 0) ∧
    (∀ (m : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      Differentiable ℂ (root m ∘ e)) ∧
    ∀ lam, r.IsRegularParameter hA hT R lam → ∀ j,
      IsCoverTranslationPolynomialSolution b (∏ m, (X - C (root m lam)))
        (coverSubgroupConstantTerm (iV ≫ q) jV (eisensteinSeries hK π σ (φ j) lam))

set_option maxHeartbeats 850000 in
theorem coverRegularConstantTermPolynomial
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ _ jU)
    {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
    (hjV : IsUnipotentLift π σ _ jV)
    (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    {Ix : Type w} [Fintype Ix] (φ : Ix → E → ℂ)
    (hφ : ∀ j, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho (φ j))
    {t : AdelicGroupPoints F r.data.T.toGrp}
    (ht : t ∈ PositiveRealTorus.intrinsicSubgroup F r.data.T)
    {b : E} (hb : π b = map F r.data.T.toGrp G r.data.i t)
    (hcent : ∀ (m' : AdelicGroupPoints F M') (g : E),
      π g = map F M' G (l' ≫ q) m' → Commute b g)
    (pr : Q ⟶ M') (hpr : l' ≫ pr = 𝟙 M')
    (τ' : r.data.T.toGrp ⟶ M') (hτ' : τ' ≫ l' ≫ q = r.data.i)
    {J : Type u} [Fintype J] (S : J → ConstantTermSummand p iU q iV l' r.data.i K)
    (hrep : IsDoubleCosetRepresentatives F q p fun j => (S j).w) :
    CoverRegularConstantTermPolynomialStatement (π := π) (σ := σ) r hA hT hK jV b φ := by
  classical
  unfold CoverRegularConstantTermPolynomialStatement
  choose jUS hjUS using fun s : J => (coverUnipotentLift F G (S s).U' ((S s).iU' ≫ (S s).f ≫ p)
    (S s).closedU (S s).radicalU.1.isUnipotent (by let := (S s).radicalU.1.smooth; infer_instance)
    E π σ hπ hσ).exists
  choose jVS hjVS using fun s : J => (coverUnipotentLift F G (S s).V' ((S s).iV' ≫ (S s).g' ≫ q)
    (S s).closedV (S s).radicalV.1.isUnipotent (S s).finiteTypeV' E π σ hπ hσ).exists
  let term (j : J) (z : Ix) := (S j).coverTerm π σ (jUS j) (jVS j) (φ z)
  let exponent (j : J) : ComplexCharacterParameter F P →ₗ[ℂ] ℂ :=
    complexParameterEval (characterLog F P ((S j).torusPoint t))
  choose D κ hD hκ hAnn using fun (j : J) (z : Ix) =>
    (S j).cover_exists_untwisted_annihilator hG r.isCompatible.parabolic hU r.isCompatible.levi
      r.isCompatible.maximalSplit hV hmulQ hπ hσ hjU (hjUS j) (hjVS j) hmax rho hsmooth hcalc hrho
      (φ z) (hφ z) ht hb hcent hK' pr hpr τ' hτ'
  choose R hR using fun z : Ix => coverEisensteinConstantTerm F G P M U Q V A p iU l a r hA hT q iV J
    (fun j => (S j).w) (fun j => (S j).P') (fun j => (S j).U') (fun j => (S j).Q') (fun j => (S j).V')
    (fun j => (S j).f) (fun j => (S j).iU') (fun j => (S j).g') (fun j => (S j).iV')
    hG hU hQ hV hrep (fun j => (S j).parabolicP) (fun j => (S j).radicalU)
    (fun j => (S j).parabolicQ) (fun j => (S j).radicalV) (fun j => (S j).datum)
    E π σ hπ hσ jU jV jUS jVS hjU hjV hjUS hjVS K hK (fun j => (S j).iwasawa)
    rho (φ z) (hφ z).2.1.1 (hφ z).1 (hφ z).2.2.2.2
  let R₀ : ℝ := ∑ z : Ix, |R z|
  have hreg (lam) (hlam : r.IsRegularParameter hA hT R₀ lam) (z : Ix) :
      r.IsRegularParameter hA hT (R z) lam :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |R z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ z))) hlam
  have hInt (lam) (hlam : r.IsRegularParameter hA hT R₀ lam) (j : J) (z : Ix) (e : E) :
      Integrable (intertwiningIntegrand (S j).iwasawa π σ (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q)
        (jVS j) (S j).w (coverSubgroupConstantTerm ((S j).iU' ≫ (S j).f ≫ p) (jUS j) (φ z))
        (parameterRestrict (S j).f lam) e)
        (intertwiningMeasure F ((S j).f ≫ p) (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q)
          (innerAdelicPoint F G (S j).w)) := by
    let d₀ : RelativeRationalCosets F ((S j).g' ≫ q) q := Quotient.mk _ 1
    let g₀ := rationalImageLift q σ d₀.out
    have h := (hR z lam (hreg lam hlam z) (g₀⁻¹ * e)).1 j d₀
    change Integrable (intertwiningIntegrand (S j).iwasawa π σ (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q)
      (jVS j) (S j).w (coverSubgroupConstantTerm ((S j).iU' ≫ (S j).f ≫ p) (jUS j) (φ z))
      (parameterRestrict (S j).f lam) (g₀ * (g₀⁻¹ * e))) _ at h
    rwa [mul_inv_cancel_left] at h
  let label (j : J) (z : Ix) : Multiset ((J × Ix) × ℂ) :=
    (D j z).roots.map fun c => ((j, z), c)
  let labels : Multiset ((J × Ix) × ℂ) := ∑ j, ∑ z, label j z
  let ρ (a : (J × Ix) × ℂ) (lam : ComplexCharacterParameter F P) :=
    κ a.1.1 a.1.2 * Complex.exp (exponent a.1.1 lam) * a.2
  obtain ⟨k, indices, hmem, hprod⟩ := exists_fin_enum_of_multiset' labels ρ
  refine ⟨R₀, k, fun m => ρ (indices m), ?_, ?_, fun lam hlam z => ?_⟩
  · intro m lam
    have h := hmem m
    simp only [labels, label, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_map] at h
    obtain ⟨j, z, c, hc, heq⟩ := h
    change ρ (indices m) lam ≠ 0
    rw [← heq]
    refine mul_ne_zero (mul_ne_zero (hκ _ _) (Complex.exp_ne_zero _)) ?_
    intro hc0
    change c = 0 at hc0
    rw [hc0] at hc
    exact hD _ _ (Polynomial.mem_roots'.mp hc).2
  · intro m n e
    exact (differentiable_const_mul_exp_comp (κ (indices m).1.1 (indices m).1.2)
      (exponent (indices m).1.1) n e).mul_const _
  · have hCT : coverSubgroupConstantTerm (iV ≫ q) jV (eisensteinSeries hK π σ (φ z) lam) =
        ∑ j, term j z lam := by
      funext e
      simpa only [term, ConstantTermSummand.coverTerm, intertwiningIntegral, Finset.sum_apply]
        using (hR z lam (hreg lam hlam z) e).2.2
    have heval : aeval (leftTranslationEnd b)
        ((labels.map fun a => X - C (ρ a lam)).prod) (∑ j, term j z lam) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hle : label j z ≤ labels := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ z, label j z)
          (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j))
        exact Finset.single_le_sum (f := label j) (fun _ _ => Multiset.zero_le _) (Finset.mem_univ z)
      refine aeval_multiset_prod_eq_zero_of_le b (Multiset.map_le_map hle) ?_
      simpa only [label, Multiset.map_map, Function.comp_def, ρ, exponent, parameterPower,
        complexParameterEval_apply, term] using
        hAnn j z lam (hInt lam hlam j z) (fun e => (hR z lam (hreg lam hlam z) e).2.1 j)
    intro e
    rw [hprod lam, hCT, ← aeval_leftTranslationEnd_apply b _ (Nat.lt_succ_self _)]
    simpa only [Pi.zero_apply] using congrFun heval e

end Summands

end Langlands.Covering.CentralCover
