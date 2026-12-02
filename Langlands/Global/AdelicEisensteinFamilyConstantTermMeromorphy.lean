import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Global.AdelicEisensteinFamilyRegularity
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicParabolicConstantTermAutomorphy

/-! # Constant terms of continued finite Eisenstein families

Let `E(λ)` be a pointwise meromorphic function of the parameter `λ` of a parabolic `P`, with
domain of holomorphy `D_E`, that equals a finite sum `∑_j b_j(λ) E(φ_j, λ)` of Eisenstein series
with entire coefficients `b_j` near regular parameters. Then `E(λ)` is continuous and left
`G(F)`-invariant for every `λ ∈ D_E`, and the constant term of `E(λ)` at a point along a
unipotent subgroup is meromorphic in `λ` with the same domain of holomorphy `D_E`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic

namespace EisensteinFamilyConstantTerm

/-! ### Enlarging a domain of holomorphy -/

/-- A function holomorphic on an open dense set `O` that agrees on `O ∩ D` with a function
meromorphic with domain of holomorphy `D` is meromorphic with domain of holomorphy `O`: the
local denominators of the second function serve for the first, by continuity on `O`. -/
theorem isMeromorphicOn_of_eqOn_inter {m : ℕ} {f f' : (Fin m → ℂ) → ℂ}
    {O D : Set (Fin m → ℂ)} (hO : IsOpen O) (hOd : Dense O) (hf : DifferentiableOn ℂ f O)
    (hf' : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f' D) (heq : EqOn f f' (O ∩ D)) :
    IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f O := by
  rw [isMeromorphicOn_iff] at hf' ⊢
  obtain ⟨-, hDd, -, hloc⟩ := hf'
  refine ⟨hO, hOd, hf, fun s₀ => ?_⟩
  obtain ⟨W, hWo, hWc, hsW, g, h, hg, hg0, hh, hgh⟩ := hloc s₀
  refine ⟨W, hWo, hWc, hsW, g, h, hg, hg0, hh, ?_⟩
  have hEq : EqOn (fun s => g s * f s) h ((O ∩ W) ∩ D) := fun s hs => by
    change g s * f s = h s
    rw [heq ⟨hs.1.1, hs.2⟩]
    exact hgh s ⟨hs.2, hs.1.2⟩
  have hcl : O ∩ W ⊆ closure ((O ∩ W) ∩ D) := hDd.open_subset_closure_inter (hO.inter hWo)
  exact hEq.of_subset_closure
    ((hg.mono inter_subset_right).continuousOn.mul (hf.mono inter_subset_left).continuousOn)
    (hh.mono inter_subset_right).continuousOn inter_subset_left hcl

/-- In linear coordinates: a function holomorphic in every chart on a set `O` that is open and
dense in coordinates, and that agrees on `O ∩ D` with a function meromorphic in coordinates with
domain of holomorphy `D`, is meromorphic in coordinates with domain of holomorphy `O`. -/
theorem isMeromorphicInCoordinatesOn_of_eqOn_inter {X : Type*} [AddCommGroup X] [Module ℂ X]
    {f f' : X → ℂ} {O D : Set X} (hO : IsOpenDenseInCoordinates O)
    (hf : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), DifferentiableOn ℂ (f ∘ e) (e ⁻¹' O))
    (hf' : IsMeromorphicInCoordinatesOn f' D) (heq : EqOn f f' (O ∩ D)) :
    IsMeromorphicInCoordinatesOn f O :=
  ⟨hf'.1, fun n e => isMeromorphicOn_of_eqOn_inter (hO n e).1 (hO n e).2 (hf n e) (hf'.2 n e)
    fun _ hs => heq hs⟩

/-! ### Continued Eisenstein families -/

section Continued

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- **Constant terms of continued Eisenstein families.** Let `φ_j` (`j < q`) be automorphic
functions on `U(𝔸) M(F) \ G(𝔸)`, `b_j` entire functions of the parameter, and `E` a function
of the parameter, meromorphic in coordinates at every point `g` with one domain of holomorphy
`D_E`, which in every chart equals `∑_j b_j(λ) E(φ_j, λ)` on nonempty open sets of arbitrarily
regular parameters. Then:

* `E(λ)` is continuous for every `λ ∈ D_E`;
* `E(λ)` is left invariant under `G(F)` for every `λ ∈ D_E`;
* for every smooth, connected, unipotent closed subgroup `j' : V → G` and every `g₀`, the constant term
  `λ ↦ ∫_{V(F) \ V(𝔸)} E(λ)(v g₀) dv` is meromorphic in coordinates with domain of
  holomorphy `D_E`. -/
theorem eisensteinFamily_constantTerm (hG : IsConnectedReductive G)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    {q : ℕ} {v : Fin q → AdelicGroupPoints F G → ℂ}
    (hv : ∀ j, IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho (v j))
    {b : Fin q → ComplexCharacterParameter F P → ℂ}
    (hb : ∀ j, IsMeromorphicInCoordinatesOn (b j) univ)
    {E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ}
    {DE : Set (ComplexCharacterParameter F P)}
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE)
    (hPatch : ∀ (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (R : ℝ),
      ∃ V : Set (Fin m → ℂ), IsOpen V ∧ V.Nonempty ∧
        ∀ t ∈ V, r.IsRegularParameter hA hT R (e t) ∧
          ∀ g, E (e t) g = ∑ j, b j (e t) * hK.eisensteinSeries (v j) (e t) g) :
    (∀ lam ∈ DE, Continuous (E lam)) ∧
    (∀ lam ∈ DE, IsLeftInvariantUnder F G (rationalSubgroup F G) (E lam)) ∧
    ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] (j' : H ⟶ G)
      [IsClosedImmersion j'.hom.hom.left], Smooth H.X.hom → ConnectedSpace H.X.left →
      IsUnipotent H → ∀ g₀ : AdelicGroupPoints F G,
      IsMeromorphicInCoordinatesOn (fun lam => subgroupConstantTerm F j' (E lam) g₀) DE := by
  classical
  have hfin : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hE 1).1
  let n₀ := Module.finrank ℂ (ComplexCharacterParameter F P)
  let e₀ : (Fin n₀ → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P :=
    (Module.finBasis ℂ (ComplexCharacterParameter F P)).equivFun.symm
  -- joint continuity and invariance of the family, in every chart
  have hfam := fun (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) =>
    eisensteinFamilyRegularity eisensteinPointwiseContinuation eisensteinJointRootHyperplane
      F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc hKmax hrho q v b E DE hv hb hE e
      (hPatch m e)
  -- continuity at a point of the domain from joint continuity in the chart `e₀`
  have hcontOf : ∀ {E' : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ}
      {D' : Set (ComplexCharacterParameter F P)},
      ContinuousOn (fun t : (Fin n₀ → ℂ) × AdelicGroupPoints F G => E' (e₀ t.1) t.2)
        ((e₀ ⁻¹' D') ×ˢ univ) → ∀ lam ∈ D', Continuous (E' lam) := by
    intro E' D' hc lam hlam
    have h := hc.comp_continuous (Continuous.prodMk_right (e₀.symm lam))
      (fun g => ⟨by simpa using hlam, mem_univ g⟩)
    have hfun : ((fun t : (Fin n₀ → ℂ) × AdelicGroupPoints F G => E' (e₀ t.1) t.2) ∘
        fun y => (e₀.symm lam, y)) = E' lam := by
      funext g
      simp
    rwa [hfun] at h
  refine ⟨hcontOf (hfam n₀ e₀).1, (hfam n₀ e₀).2.1, ?_⟩
  intro H _ j' _ hUs hconn hu g₀
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j')) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j' hUs hconn hu
  -- pointwise continuations of the individual series, with one domain `DP`
  obtain ⟨Ep, DP, hp, R₁, hR₁⟩ := eisensteinPointwiseContinuation F G P M U A p iU l a r hA hT hG
    hU K hK rho hsmooth hcalc hKmax hrho (Fin q) v hv
  -- regularity of each individual continuation
  have hone : ∀ j, (∀ lam ∈ DP, Continuous (Ep j lam)) ∧
      ∀ lam ∈ DP, IsLeftInvariantUnder F G (rationalSubgroup F G) (Ep j lam) := by
    intro j
    have hreg := eisensteinFamilyRegularity eisensteinPointwiseContinuation
      eisensteinJointRootHyperplane F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc
      hKmax hrho 1 (fun _ => v j) (fun _ _ => 1) (Ep j) DP (fun _ => hv j)
      (fun _ => isMeromorphicInCoordinatesOn_const (1 : ℂ)) (hp j) e₀ (by
        intro R
        obtain ⟨V, hVo, hVne, hV⟩ := hPatch n₀ e₀ (max R R₁)
        refine ⟨V, hVo, hVne, fun t ht => ⟨fun α hα => (le_max_left R R₁).trans_lt
          ((hV t ht).1 α hα), fun g => ?_⟩⟩
        have hR : r.IsRegularParameter hA hT R₁ (e₀ t) :=
          fun α hα => (le_max_right R R₁).trans_lt ((hV t ht).1 α hα)
        rw [hR₁ (e₀ t) hR j]
        simp)
    exact ⟨hcontOf hreg.1, hreg.2.1⟩
  -- the constant terms of the individual continuations
  have hct : ∀ j, IsMeromorphicInCoordinatesOn
      (fun lam => subgroupConstantTerm F j' (Ep j lam) g₀) DP := fun j =>
    UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm r hA hT
      eisensteinJointRootHyperplane hG hU hK rho hsmooth hcalc hKmax hrho (hv j) (hp j)
      ⟨R₁, fun lam hlam => hR₁ lam hlam j⟩ j' g₀
  let D₀ : Set (ComplexCharacterParameter F P) := ⋂ _ : Fin q, DP
  have hD₀ : IsOpenDenseInCoordinates D₀ :=
    isOpenDenseInCoordinates_iInter fun j => (hp j 1).isOpenDenseInCoordinates
  have hsum : IsMeromorphicInCoordinatesOn
      (fun lam => ∑ j, b j lam * subgroupConstantTerm F j' (Ep j lam) g₀) D₀ := by
    refine UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hD₀ fun j _ => ?_
    have hbe : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
        Differentiable ℂ (b j ∘ e) := fun n e => by
      have h := differentiableOn_of_isHolomorphicOn ((hb j).2 n e).2.2.1
      rw [preimage_univ] at h
      exact differentiableOn_univ.mp h
    exact (UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire hbe (hct j)).congr_mono hD₀
      (iInter_subset _ j) fun _ _ => rfl
  -- the family is the weighted sum of the individual continuations on `DE ∩ D₀`
  have hEsum : ∀ g, EqOn (fun lam => E lam g) (fun lam => ∑ j, b j lam * Ep j lam g)
      (DE ∩ ⋂ _ : Fin q, DP) := by
    intro g
    obtain ⟨V, hVo, hVne, hV⟩ := hPatch n₀ e₀ R₁
    refine eqOn_meromorphic_sum_of_eqOn_open e₀ (hE g) (fun j => hp j g) hb hVo hVne ?_
    intro t ht
    rw [(hV t ht.1).2 g]
    exact Finset.sum_congr rfl fun j _ => by rw [hR₁ (e₀ t) (hV t ht.1).1 j]
  have heq : EqOn (fun lam => subgroupConstantTerm F j' (E lam) g₀)
      (fun lam => ∑ j, b j lam * subgroupConstantTerm F j' (Ep j lam) g₀) (DE ∩ D₀) := by
    intro lam hlam
    have hfun : E lam = fun g => ∑ j, b j lam * Ep j lam g := funext fun g => hEsum g hlam
    have hDP : ∀ j : Fin q, lam ∈ DP := fun j => mem_iInter.mp hlam.2 j
    change subgroupConstantTerm F j' (E lam) g₀ =
      ∑ j, b j lam * subgroupConstantTerm F j' (Ep j lam) g₀
    rw [hfun]
    unfold subgroupConstantTerm
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · intro j _
      exact (integrable_subgroupConstantTermIntegrand j' hUs hconn hu ((hone j).1 lam (hDP j))
        (fun x hx g => (hone j).2 lam (hDP j) x (rationalImage_le_rationalSubgroup j' hx) g)
        g₀).const_mul _
  refine isMeromorphicInCoordinatesOn_of_eqOn_inter (hE 1).isOpenDenseInCoordinates
    (fun n e => ?_) hsum heq
  exact UnitaryExponent.differentiableOn_subgroupConstantTerm j' (fun s g => E (e s) g)
    ((hE 1).2 n e).1 (hfam n e).1
    (fun g => differentiableOn_of_isHolomorphicOn ((hE g).2 n e).2.2.1)
    (fun s hs c hc g => (hfam n e).2.1 (e s) hs c hc g) g₀

end Continued

end EisensteinFamilyConstantTerm

end Langlands.Global
