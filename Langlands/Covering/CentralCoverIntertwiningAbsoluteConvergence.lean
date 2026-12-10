import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence
import Langlands.Covering.CentralCoverEisensteinRationalCosets
import Langlands.Global.AdelicIntertwiningConvergenceReduction
import Langlands.Global.LeftCosetImageMajorant
import Langlands.Global.RepresentedAdelicSubgroupQuotient
import Langlands.Automorphic.GroupSchemeInvariantForms

/-! # Absolute convergence of intertwining integrals on a finite central covering

An integrable majorant for the intertwining integrand on the covering, obtained by the
absolute-convergence argument of Mœglin–Waldspurger II.1.6 (i). For a function `φ` on the
covering, left invariant under the covering inducing subgroup and of moderate growth, there is a
threshold `R` such that the integrand `v ↦ φ_λ(σ(w)⁻¹ ι_V(v) g)` of the intertwining integral is
dominated by one integrable function on `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)`, uniformly for `g` in a
compact set of the covering and `λ` in a compact set of parameters regular for `R`
(`exists_coverIntertwiningIntegrand_majorant`). The other assertions of II.1.6 (i), dependence
on the rational double coset `M'(F) w M(F)` and membership in the `wπ` automorphic summand, are
not treated here.

The proof is the one of `Langlands.Global.intertwiningAbsoluteConvergence_of_eisenstein`, with
the summable majorant of the covering Eisenstein terms from `coverEisensteinAbsoluteConvergence`.
Write `V(𝔸) = V(F) Ω` with `Ω` compact. For `v = δ ω`, the lift `ι_V` agrees with `σ` on
`δ ∈ V(F)`, so `σ(w)⁻¹ ι_V(δ ω) g = σ(w⁻¹ δ) ι_V(ω) g` and the value `φ_λ(σ(w)⁻¹ ι_V(v) g)` is
the Eisenstein term at the coset `P(F) w⁻¹ δ` and the point `ι_V(ω) g` of the compact set
`ι_V(Ω) C`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Automorphic.GroupSchemeFunctions
open scoped CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} {iV : V ⟶ Q} {l' : M' ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}

include r in
/-- **Integrable domination of the covering intertwining integrand**, by the absolute-convergence
argument of Mœglin–Waldspurger II.1.6 (i): for a threshold `R`, one integrable function bounds
the integrand uniformly for `g` in a compact set `C` and parameters `e s` with `s` in a compact
set `Λ` of `R`-regular parameters. -/
theorem exists_coverIntertwiningIntegrand_majorant
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hq : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hmul : IsIso (subgroupMultiplication l' iV)) (hw : IsWeylConjugation p l q l' w c)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hjV : IsUnipotentLift π σ
      (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) jV)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) {φ : E → ℂ}
    (hinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hgrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, ∀ C : Set E, IsCompact C →
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
        (Λ : Set (Fin n → ℂ)), IsCompact Λ →
        (∀ s ∈ Λ, r.IsRegularParameter hA hT R (e s)) →
        ∃ b : LeftCosetSpace
            (intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)) → ℝ,
          Integrable b (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)) ∧
          ∀ x, ∀ g ∈ C, ∀ s ∈ Λ,
            ‖intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ (e s) g x‖ ≤ b x := by
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hinv hgrowth
  refine ⟨R, fun C hC n e Λ hΛ hreg => ?_⟩
  have hclosed : IsClosed (AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (iV ≫ q)) : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iV ≫ q)
  have : LocallyCompactSpace (AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (iV ≫ q))) := hclosed.locallyCompactSpace
  obtain ⟨Ω, hΩ, hcov⟩ := AdelicSubgroupPoints.exists_isCompact_rational_mul_mem_range F
    (iV ≫ q) hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  obtain ⟨bE, hbE, hbound⟩ := hR
    ((fun x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) × E =>
      jV x.1 * x.2) '' (Ω ×ˢ C))
    ((hΩ.prod hC).image ((hjV.continuous.comp continuous_fst).mul continuous_snd)) n e Λ hΛ hreg
  have hcls : ∀ δ δ' : AdelicSubgroupPoints.rationalSubgroup F G
      (SubgroupFunctor.range (iV ≫ q)),
      intertwiningRationalCoset F p w δ = intertwiningRationalCoset F p w δ' →
      (δ' : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) *
        (δ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)))⁻¹ ∈
        intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w) := by
    intro δ δ' h
    have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
    rw [parabolicRationalSubgroup, Subgroup.mem_subgroupOf] at hrel
    obtain ⟨z, -, hz⟩ := hrel
    exact mul_inv_mem_intertwiningRationalSubgroup r w hG hU hq hV hmul hw δ.2 δ'.2 ⟨z, hz⟩
  have : Countable (AdelicGroupPoints.rationalSubgroup F G) :=
    LeftCosetSpace.countable_of_isDiscrete _ (AdelicGroupPoints.isDiscrete_rationalSubgroup F G)
  have : (AdelicSubgroupPoints.normalizedHaarMeasure F G
      (SubgroupFunctor.range (iV ≫ q))).IsMulLeftInvariant := by
    unfold AdelicSubgroupPoints.normalizedHaarMeasure
    infer_instance
  have hΩν : AdelicSubgroupPoints.normalizedHaarMeasure F G
      (SubgroupFunctor.range (iV ≫ q)) Ω ≠ ∞ := by
    rw [AdelicSubgroupPoints.normalizedHaarMeasure, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top ?_ hΩ.measure_lt_top.ne
    rw [AdelicSubgroupPoints.quotientMassNormalizer, ne_eq, ENNReal.inv_eq_top]
    exact Measure.measure_univ_ne_zero.mpr
      (AdelicSubgroupPoints.rationalQuotientHaarMeasure_ne_zero F G _)
  obtain ⟨bI, hbI, hbIβ⟩ := LeftCosetSpace.exists_integrable_majorant_of_cover
    (AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iV ≫ q)))
    (intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w))
    (isDiscrete_intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w))
    (AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range (iV ≫ q)))
    hΩ hΩν (intertwiningRationalCoset F p w) hcls hbE
  refine ⟨bI, hbI, fun x g hg s hs => ?_⟩
  obtain ⟨ρ₀, hρ₀, hρ₀v⟩ := hcov (Quotient.out x)
  let δ : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iV ≫ q)) :=
    ⟨ρ₀⁻¹, inv_mem hρ₀⟩
  have hx : LeftCosetSpace.mk _ (((δ : AdelicSubgroupPoints.rationalSubgroup F G
      (SubgroupFunctor.range (iV ≫ q))) : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (iV ≫ q))) * (ρ₀ * Quotient.out x)) = x := by
    change LeftCosetSpace.mk _ (ρ₀⁻¹ * (ρ₀ * Quotient.out x)) = x
    rw [← mul_assoc]
    simp only [inv_mul_cancel, one_mul]
    exact LeftCosetSpace.mk_out _ x
  have hbx := hbIβ δ _ hρ₀v
  rw [hx] at hbx
  refine le_trans (le_of_eq ?_) ((hbound _ _ ⟨(ρ₀ * Quotient.out x, g), ⟨hρ₀v, hg⟩, rfl⟩ s hs).trans
    hbx)
  -- The rational representative `w⁻¹ δ` of the coset.
  let γr : rationalSubgroup F G :=
    ⟨_, inv_innerAdelicPoint_mul_mem_rationalSubgroup F w δ⟩
  have hγ : Quotient.mk _ γr = intertwiningRationalCoset F p w δ := rfl
  rw [parameterTwist_eq_of_representative hK hσ hjU hinv r.isCompatible.levi hU (e s) _ _ γr hγ]
  have hρ₀G : (ρ₀ : AdelicGroupPoints F G) ∈ AdelicGroupPoints.rationalSubgroup F G := by
    obtain ⟨y, hy⟩ := hρ₀
    rw [← hy]
    exact ⟨y.val, rfl⟩
  have hρ₀σ : jV ρ₀ = σ ⟨(ρ₀ : AdelicGroupPoints F G), hρ₀G⟩ := hjV.rational ρ₀ _
  have hγr : σ γr = (σ (rationalInnerPoint F G w))⁻¹ * (jV ρ₀)⁻¹ := by
    rw [hρ₀σ, ← map_inv, ← map_inv, ← map_mul]
    rfl
  rw [hγr]
  simp only [intertwiningIntegrand, map_mul, mul_assoc, inv_mul_cancel_left]

end Langlands.Covering.CentralCover
