import Langlands.Covering.CentralCoverConstantTermIdentitySummand
import Langlands.Covering.CentralCoverConstantTermSummandExponents
import Langlands.Covering.CentralCoverEisensteinConstantTerm
import Langlands.Covering.CentralCoverUnipotentLift
import Langlands.Covering.CentralCoverWeylSeparation
import Langlands.Global.IntertwiningDifference.StandardCase
import Langlands.Global.AdelicEisensteinStandardizationReduction

/-! # The covering difference-polynomial identity for a standard target -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator
  innerAdelicPoint innerAdelicPoint_eq_rational)
open Langlands.Aubert.General.RationalPointFamily

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {E : Type v} [Group E]

/-- In the regular region, a fixed polynomial annihilates the covering intertwining
operator, and a polynomial with entire roots annihilates the twisted constant term
minus that operator. Some parameter separates the two sets of roots. The translation
is by a lift of a point of the target parabolic. -/
def CoverDifferenceConclusion [LocallyOfFiniteType G.X.hom]
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (iU : U ⟶ P) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (jV : parabolicUnipotentImage F q iV →* E) (φ : E → ℂ) : Prop :=
  ∃ (b : E) (f : ℂ[X]) (k : ℕ) (root : Fin k → ComplexCharacterParameter F P → ℂ),
    (∃ x : AdelicGroupPoints F Q, π b = map F Q G q x) ∧
    (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      Differentiable ℂ (root j ∘ e)) ∧
    (∃ lam₀ : ComplexCharacterParameter F P, ∀ j, f.eval (root j lam₀) ≠ 0) ∧
    ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R lam →
      IsCoverTranslationPolynomialSolution b f
        (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam) ∧
      IsCoverTranslationPolynomialSolution b (∏ j, (X - C (root j lam)))
        (fun e => hK'.heightPower (-weylParameter l c π' lam) (π e) *
            coverSubgroupConstantTerm (iV ≫ q)
              (jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)))
              (eisensteinSeries hK π σ φ lam) e -
          intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam e)

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [TopologicalSpace E] [IsTopologicalGroup E]

/-- A simultaneous difference-polynomial conclusion for a family of inducing
functions, with integrability of each intertwining integrand in the regular region. -/
def CoverDifferenceFamilyConclusion
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (iU : U ⟶ P) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (jV : parabolicUnipotentImage F q iV →* E) {Ix : Type w} (φ : Ix → E → ℂ) : Prop :=
  let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
  ∃ (b : E) (f : ℂ[X]) (k : ℕ) (root : Fin k → ComplexCharacterParameter F P → ℂ),
    (∃ x : AdelicGroupPoints F Q, π b = map F Q G q x) ∧
    (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      Differentiable ℂ (root j ∘ e)) ∧
    (∃ lam₀ : ComplexCharacterParameter F P, ∀ j, f.eval (root j lam₀) ≠ 0) ∧
    ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R lam →
      ∀ j : Ix,
        (∀ e, Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) lift w (φ j) lam e)
          (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w))) ∧
        IsCoverTranslationPolynomialSolution b f
          (intertwiningOperator hK hK' π σ iU l iV jV c π' w (φ j) lam) ∧
        IsCoverTranslationPolynomialSolution b (∏ m, (X - C (root m lam)))
          (fun e => hK'.heightPower (-weylParameter l c π' lam) (π e) *
              coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hK π σ (φ j) lam) e -
            intertwiningOperator hK hK' π σ iU l iV jV c π' w (φ j) lam e)

omit [IsAffineHom G.X.hom] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsAffine Q.X.left] [IsClosedImmersion q.hom.hom.left]
  [IsTopologicalGroup E] in
private theorem integrable_coverIntertwining_of_identityMaps [IsAffine U.X.left]
    (p₁ : P ⟶ G) [IsClosedImmersion p₁.hom.hom.left] [IsClosedImmersion (iU ≫ p₁).hom.hom.left]
    (q₁ : Q ⟶ G) [IsClosedImmersion (iV ≫ q₁).hom.hom.left] (hp₁ : p₁ = p) (hq₁ : q₁ = q)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E) (hπ : IsFiniteCentralCovering π)
    (jU : parabolicUnipotentImage F p iU →* E)
    (jU₁ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p₁)) →* E)
    (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E)
    (jV₁ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q₁)) →* E)
    (hjU : IsUnipotentLift π σ _ jU) (hjU₁ : IsUnipotentLift π σ _ jU₁)
    (hjV : IsUnipotentLift π σ _ jV) (hjV₁ : IsUnipotentLift π σ _ jV₁)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK₁ : IsIwasawaCompact p₁ K)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) {φ : E → ℂ}
    (hφ : ∀ n : parabolicUnipotentImage F p iU, ∀ e, φ (jU n * e) = φ e)
    (lam lam₁ : ComplexCharacterParameter F P) (hlam : lam₁ = lam) (e : E)
    (hint : Integrable (intertwiningIntegrand hK₁ π σ iU (iV ≫ q₁) jV₁ w
      (coverSubgroupConstantTerm (iU ≫ p₁) jU₁ φ) lam₁ e)
      (intertwiningMeasure F p₁ iU (iV ≫ q₁) (innerAdelicPoint F G w))) :
    Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ lam e)
      (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)) := by
  subst p₁ q₁ lam₁
  let : Smooth U.X.hom := hU.1.smooth
  let : Smooth V.X.hom := hV.1.smooth
  have hUeq : jU₁ = jU := (unipotentLift_eq_of_le hπ (iU ≫ p) hU.1.isUnipotent le_rfl
    hjU₁.lift hjU.lift).trans (by ext n; rfl)
  have hVeq : jV₁ = jV := (unipotentLift_eq_of_le hπ (iV ≫ q) hV.1.isUnipotent le_rfl
    hjV₁.lift hjV.lift).trans (by ext n; rfl)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iU ≫ p))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU ≫ p) hU.1.smooth
      hU.1.connectedSpace hU.1.isUnipotent
  have hCT : coverSubgroupConstantTerm (iU ≫ p) jU₁ φ = φ :=
    coverSubgroupConstantTerm_eq_self (iU ≫ p) jU₁ (fun n e => by rw [hUeq]; exact hφ n e)
  simpa only [hCT, hVeq] using hint

/-- In the standard case, covering split-component finiteness gives the difference
equations and regular integrability simultaneously for finitely many inducing functions. -/
theorem coverDifference_of_standard_family
    (hExp : CoverConstantTermSplitComponentFinitenessStatement.{u, v})
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (π' : Q ⟶ M') (n : normalizerPoints r.data.i) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hπ' : l' ≫ π' = 𝟙 M') (hW : IsWeylConjugation p l q l' n.val c)
    (Qf : Finset (SimpleRoot r.data.i r.data.ν))
    (hq : SubgroupFunctor.range q =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf))
    (hlq : SubgroupFunctor.range (l' ≫ q) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf))
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
    (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) (hK₀ : IsIwasawaCompact (Standard.parabolicHom r.data.i r.data.ν ∅) K)
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    {Ix : Type w} [Fintype Ix]
    (φ : Ix → E → ℂ) (hφ : ∀ z, IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ iU l jU) (K.comap (ofInfinite F G).toMonoidHom) rho (φ z)) :
    CoverDifferenceFamilyConclusion r hA hT iU iV π' n.val c hK hK' π σ jV φ := by
  classical
  have hi := r.isCompatible.maximalSplit
  have hν := r.isCompatible.generic
  have hl := r.isCompatible.levi
  have hP := r.isCompatible.parabolic
  have := r.finite_simpleRoots.to_subtype
  let Pf : Finset (SimpleRoot r.data.i r.data.ν) :=
    (Set.toFinite {α : SimpleRoot r.data.i r.data.ν | α.val ∈ r.data.J}).toFinset
  have hI (α : SimpleRoot r.data.i r.data.ν) : α ∈ Pf ↔ α.val ∈ r.data.J := by
    simp only [Pf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hPf : rootSet r.data.i r.data.ν Pf = r.data.J := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact (hI β).mp hβ
    · intro hα
      exact ⟨⟨α, r.isCompatible.subset_simpleRoots hα⟩, (hI _).mpr hα, rfl⟩
  have hp : SubgroupFunctor.range p =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Pf) := by
    rw [hPf]; exact r.isCompatible.parabolic_eq
  have hlp : SubgroupFunctor.range (l ≫ p) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Pf) := by
    rw [hPf]; exact r.isCompatible.levi_eq
  let : IsClosedImmersion (l ≫ p).hom.hom.left := hl.isClosedSubgroup.comp
    (inferInstance : IsClosedImmersion p.hom.hom.left)
  let : IsClosedImmersion (l' ≫ q).hom.hom.left := hl'.isClosedSubgroup.comp
    (inferInstance : IsClosedImmersion q.hom.hom.left)
  have hrepL : (standardLevi r.data.i r.data.ν r.data.J).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.isCompatible.levi_eq⟩
  have hrepL' : (standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf)).IsRepresentedBy
      (l' ≫ q) := ⟨Over.mono_of_mono_left _, hlq⟩
  let τ := standardLeviTorusFactor r.data.i r.data.ν r.data.J hrepL
  let τ' := standardLeviTorusFactor r.data.i r.data.ν _ hrepL'
  have hτ : τ ≫ l ≫ p = r.data.i := standardLeviTorusFactor_comp _ _ _ hrepL
  have hτ' : τ' ≫ l' ≫ q = r.data.i := standardLeviTorusFactor_comp _ _ _ hrepL'
  obtain ⟨I, hIfin, S, hS0, hrep⟩ := exists_standardFamily hG hi hν Pf Qf hp hl hlp hU hq hl'
    hlq hV hK₀ hP hQ hmulQ n hW hK τ hτ τ' hτ'
  let J := Unit ⊕ I
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  let liftV := jV.comp incl
  have hliftV : IsUnipotentLift π σ _ liftV := by
    refine ⟨hjV.continuous.comp ?_, fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
    exact continuous_subtype_val.subtype_mk _
  choose jUS hjUS using fun s : J => (coverUnipotentLift F G (S s).U' ((S s).iU' ≫ (S s).f ≫ p)
    (S s).closedU (S s).radicalU.1.isUnipotent (by let := (S s).radicalU.1.smooth; infer_instance)
    E π σ hπ hσ).exists
  choose jVS hjVS using fun s : J => (coverUnipotentLift F G (S s).V' ((S s).iV' ≫ (S s).g' ≫ q)
    (S s).closedV (S s).radicalV.1.isUnipotent (S s).finiteTypeV' E π σ hπ hσ).exists
  obtain ⟨mu, t, b, ht, hb, hcent, hsep⟩ := coverWeylSeparation F G P M Q M' A p l a r hG hA
    q l' n.val c n.property hW E π hπ
  let y₀ := map F M P l (map F M' M c (map F r.data.T.toGrp M' τ' t))
  have hbq : π b = map F Q G q (map F M' Q l' (map F r.data.T.toGrp M' τ' t)) := by
    rw [hb, ← hτ', map_comp_apply_of_hom, map_comp_apply_of_hom (p := q)]
  have hy₀ : map F P G p y₀ = (innerAdelicPoint F G n.val)⁻¹ * π b * innerAdelicPoint F G n.val := by
    rw [show y₀ = map F M P l (map F M' M c (map F r.data.T.toGrp M' τ' t)) from rfl, hW.adelic_comp_eq,
      ← hbq]
  let term (j : J) (z : Ix) := (S j).coverTerm π σ (jUS j) (jVS j) (φ z)
  let χ (lam : ComplexCharacterParameter F P) (e : E) :=
    hK'.heightPower (-weylParameter l c π' lam) (π e)
  let Aexp : J → ComplexCharacterParameter F P →ₗ[ℂ] ℂ := fun j =>
    complexParameterEval (characterLog F P ((S j).torusPoint t) - characterLog F P y₀)
  choose D κ hD0 hDe hκ hAnn using fun (j : J) (z : Ix) =>
    (S j).cover_exists_annihilation_exp hExp hG hP hU hl hi hV hmulQ hπ hσ hjU (hjUS j) (hjVS j)
      hmax rho hsmooth hcalc hrho (φ z) (hφ z) ht hb hcent hK' c π' hπ' τ' hτ'
  choose R hR using fun z : Ix => coverEisensteinConstantTerm F G P M U Q V A p iU l a r hA hT q iV J
    (fun j => (S j).w) (fun j => (S j).P') (fun j => (S j).U') (fun j => (S j).Q') (fun j => (S j).V')
    (fun j => (S j).f) (fun j => (S j).iU') (fun j => (S j).g') (fun j => (S j).iV')
    hG hU hQ hV hrep (fun j => (S j).parabolicP) (fun j => (S j).radicalU)
    (fun j => (S j).parabolicQ) (fun j => (S j).radicalV) (fun j => (S j).datum)
    E π σ hπ hσ jU liftV jUS jVS hjU hliftV hjUS hjVS K hK (fun j => (S j).iwasawa)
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
  have hAnnreg (lam) (hlam : r.IsRegularParameter hA hT R₀ lam) (j : J) (z : Ix) :
      aeval (leftTranslationEnd b)
        ((D j z).roots.map fun w => X - C (κ j z * Complex.exp (Aexp j lam) * w)).prod
        (fun e => χ lam e * term j z lam e) = 0 :=
    hAnn j z lam (hInt lam hlam j z) (fun e => (hR z lam (hreg lam hlam z) e).2.1 j)
  let j₀ : J := Sum.inl ()
  have hw0 : (S j₀).w = n.val := by rw [hS0]; rfl
  have hx0 : (S j₀).torusPoint t = y₀ :=
    (isClosedEmbedding_map F P G p).injective (by
      rw [ConstantTermSummand.map_torusPoint, hw0, hy₀, hb])
  have hA0 (lam : ComplexCharacterParameter F P) : Aexp j₀ lam = 0 := by
    simp only [Aexp, hx0, sub_self, complexParameterEval_apply, map_zero]
  have hsepj (j : I) : realParameterPairing F P mu
      (characterLog F P ((S (Sum.inr j)).torusPoint t) - characterLog F P y₀) ≠ 0 := by
    refine hsep (S (Sum.inr j)).w (S (Sum.inr j)).normalizing ?_ _ _
      (by rw [hb]; exact ConstantTermSummand.map_torusPoint _ _) hy₀
    rintro ⟨x, hx, y, hy, hxy⟩
    have hz : innerAdelicPoint F G (S (Sum.inr j)).w ∈ rationalSubgroup F G := by
      rw [innerAdelicPoint_eq_rational]
      exact ⟨_, rfl⟩
    obtain ⟨j', -, huniq⟩ := hrep _ hz
    have h1 := huniq (Sum.inr j) ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩
    have h2 := huniq j₀ ⟨x, hx, y, hy, by beta_reduce; rw [hw0]; exact hxy⟩
    exact Sum.inr_ne_inl (h1.trans h2.symm)
  let f₀ (z : Ix) : ℂ[X] := ((D j₀ z).roots.map fun w => X - C (κ j₀ z * w)).prod
  let f : ℂ[X] := ∏ z, f₀ z
  have hf : f.Monic := monic_prod_of_monic _ _ fun z _ =>
    monic_multiset_prod_of_monic _ _ fun w _ => monic_X_sub_C _
  have hterm0_aux (W : ConstantTermSummand p iU q iV l' r.data.i K)
      (hW0 : W = ConstantTermSummand.ofWeylConjugation hP hU hl hQ hV hmulQ hW n.property
        hK τ hτ τ' hτ') :
      ∀ (kU : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (W.iU' ≫ W.f ≫ p)) →* E)
        (kV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (W.iV' ≫ W.g' ≫ q)) →* E),
        IsUnipotentLift π σ _ kU → IsUnipotentLift π σ _ kV →
        ∀ z lam e, W.coverTerm π σ kU kV (φ z) lam e =
          intertwiningIntegral hK π σ iU (iV ≫ q) liftV n.val (φ z) lam e ∧
          (Integrable (intertwiningIntegrand W.iwasawa π σ W.iU' (W.iV' ≫ W.g' ≫ q) kV W.w
            (coverSubgroupConstantTerm (W.iU' ≫ W.f ≫ p) kU (φ z)) (parameterRestrict W.f lam) e)
            (intertwiningMeasure F (W.f ≫ p) W.iU' (W.iV' ≫ W.g' ≫ q) (innerAdelicPoint F G W.w)) →
            Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) liftV n.val (φ z) lam e)
              (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G n.val))) := by
    subst W
    intro kU kV hkU hkV z lam e
    let W₀ := ConstantTermSummand.ofWeylConjugation hP hU hl hQ hV hmulQ hW n.property hK τ hτ τ' hτ'
    let : IsAffine U.X.left := W₀.affineU'
    let : IsClosedImmersion (𝟙 P ≫ p).hom.hom.left := W₀.closedP
    let : IsClosedImmersion (iU ≫ 𝟙 P ≫ p).hom.hom.left := W₀.closedU
    let : IsClosedImmersion (iV ≫ 𝟙 Q ≫ q).hom.hom.left := W₀.closedV
    have hlam : parameterRestrict (𝟙 P) lam = lam := by rw [parameterRestrict_id]; rfl
    constructor
    · exact coverConstantTermIdentitySummand F G P M U Q M' V p iU l q iV l' n.val c hW hU hl hV hmulQ
        E π σ hπ hσ jU liftV hjU hliftV (𝟙 P ≫ p) (𝟙 Q ≫ q) (Category.id_comp _) (Category.id_comp _)
        kU kV hkU hkV K hK _ (φ z) (hφ z).1 lam (parameterRestrict (𝟙 P) lam) hlam e
    · exact integrable_coverIntertwining_of_identityMaps (𝟙 P ≫ p) (𝟙 Q ≫ q)
        (Category.id_comp _) (Category.id_comp _) hU hV π σ hπ jU kU liftV kV hjU hkU hliftV hkV
        hK W₀.iwasawa n.val (fun n e => (hφ z).1 _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e)
        lam (parameterRestrict (𝟙 P) lam) hlam e
  have hterm0 (z lam e) :
      term j₀ z lam e = intertwiningIntegral hK π σ iU (iV ≫ q) liftV n.val (φ z) lam e :=
    (hterm0_aux _ hS0 _ _ (hjUS j₀) (hjVS j₀) z lam e).1
  let op := fun z lam => intertwiningOperator hK hK' π σ iU l iV jV c π' n.val (φ z) lam
  have hop (z lam) : (fun e => χ lam e * term j₀ z lam e) = op z lam := by
    funext e
    rw [hterm0]
    rfl
  have hfann (lam) (hlam : r.IsRegularParameter hA hT R₀ lam) (z : Ix) :
      aeval (leftTranslationEnd b) f (op z lam) = 0 := by
    apply aeval_eq_zero_of_dvd _ (Finset.dvd_prod_of_mem f₀ (Finset.mem_univ z))
    simpa only [hA0, Complex.exp_zero, mul_one, hop, f₀] using hAnnreg lam hlam j₀ z
  let Φ : Ix → ComplexCharacterParameter F P → E → ℂ := fun z lam e =>
    χ lam e * coverSubgroupConstantTerm (iV ≫ q) liftV (eisensteinSeries hK π σ (φ z) lam) e - op z lam e
  let Ψ : I → Ix → ComplexCharacterParameter F P → E → ℂ := fun j z lam e =>
    χ lam e * term (Sum.inr j) z lam e
  let Sreg := {lam | r.IsRegularParameter hA hT R₀ lam}
  have hΦ : ∀ lam ∈ Sreg, ∀ j, Φ j lam = ∑ i, Ψ i j lam := by
    intro lam hlam z
    funext e
    have h := (hR z lam (hreg lam hlam z) e).2.2
    change coverSubgroupConstantTerm (iV ≫ q) liftV (eisensteinSeries hK π σ (φ z) lam) e =
      ∑ j : Unit ⊕ I, term j z lam e at h
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at h
    simp only [Φ, Ψ, Finset.sum_apply]
    rw [h, ← Finset.mul_sum]
    have h0 := congrFun (hop z lam) e
    change χ lam e * term j₀ z lam e = op z lam e at h0
    rw [← h0]
    ring
  obtain ⟨k, root, hdiff, hseproot, hroot⟩ := exists_roots_of_terms b f hf.ne_zero
    (fun j => κ (Sum.inr j)) (fun j => hκ (Sum.inr j)) (fun j => Aexp (Sum.inr j))
    (fun j => D (Sum.inr j)) (fun j => hDe (Sum.inr j)) Sreg Φ Ψ hΦ
    (fun lam hlam j z => hAnnreg lam hlam (Sum.inr j) z) (parameterOfReal mu)
    (fun j => realParameterPairing F P mu
      (characterLog F P ((S (Sum.inr j)).torusPoint t) - characterLog F P y₀))
    (fun j => by simp only [Aexp, complexParameterEval_apply, complexParameterPairing_parameterOfReal])
    hsepj
  refine ⟨b, f, k, root, ⟨_, hbq⟩, hdiff, hseproot, R₀, fun lam hlam z => ⟨?_, ?_, ?_⟩⟩
  · intro e
    exact (hterm0_aux _ hS0 _ _ (hjUS j₀) (hjVS j₀) z lam e).2 (hInt lam hlam j₀ z e)
  · intro e
    rw [← aeval_leftTranslationEnd_apply b f (Nat.lt_succ_self _), hfann lam hlam z, Pi.zero_apply]
  · intro e
    have h := congrFun (hroot lam hlam z) e
    rwa [aeval_leftTranslationEnd_apply b _ (Nat.lt_succ_self _), Pi.zero_apply] at h

/-- The covering difference-polynomial conclusion for a single inducing function
with standard target and rational normalizer representative. -/
theorem coverDifference_of_standard
    (hExp : CoverConstantTermSplitComponentFinitenessStatement.{u, v})
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (π' : Q ⟶ M') (n : normalizerPoints r.data.i) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hπ' : l' ≫ π' = 𝟙 M') (hW : IsWeylConjugation p l q l' n.val c)
    (Qf : Finset (SimpleRoot r.data.i r.data.ν))
    (hq : SubgroupFunctor.range q =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf))
    (hlq : SubgroupFunctor.range (l' ≫ q) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf))
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
    (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) (hK₀ : IsIwasawaCompact (Standard.parabolicHom r.data.i r.data.ν ∅) K)
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    (φ : E → ℂ) (hφ : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ) :
    CoverDifferenceConclusion r hA hT iU iV π' n.val c hK hK' π σ jV φ := by
  obtain ⟨b, f, k, root, hb, hdiff, hsep, R, hR⟩ :=
    coverDifference_of_standard_family hExp r hA hT π' n c hG hU hQ hV hl' hmulQ hπ' hW Qf hq hlq
      π σ hπ hσ jU jV hjU hjV K hK hK' hK₀ hmax rho hsmooth hcalc hrho
      (Ix := Unit) (fun _ => φ) (fun _ => hφ)
  exact ⟨b, f, k, root, hb, hdiff, hsep, R, fun lam hlam => (hR lam hlam ()).2⟩

end Langlands.Covering.CentralCover
