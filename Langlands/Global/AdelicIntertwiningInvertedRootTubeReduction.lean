import Langlands.Global.AdelicIntertwiningInvertedRootExpansionStatement
import Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityStatement
import Langlands.Global.AdelicIntertwiningIntegrability
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicLeviPairingAutomorphicTests
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicStandardConstantTermTwist
import Langlands.Global.AdelicLeviPairingExpansion
import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Analysis.Meromorphic.RootHyperplanePoles
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.SeveralComplex.ConvexIntegralDomain

/-! # Tested intertwining terms on the inverted-root tube from an inverted-root expansion

Bernstein–Lapid, Theorem 2.3 (3), §2.2 and §8.6; Mœglin–Waldspurger II.1.6 (iv). The theorem
`intertwiningInvertedRootTubeReduction` derives the continuation of the tested intertwining
terms with poles along the inverted roots and agreement on the whole inverted-root tube
(`IntertwiningInvertedRootCuspidalTestContinuationStatement`) from an expansion of the operator
`M(n, μ) φ'` with inverted-root poles on the regular region
(`IntertwiningInvertedRootExpansionStatement`) and the absolute convergence of the intertwining
integral on the inverted-root tube (`IntertwiningInvertedRootIntegrabilityStatement`).

The tube is open and convex in every linear chart; the operator is holomorphic on it because the
norm of the integrand is convex in the parameter; the identity theorem carries the expansion
from the regular region to the whole tube once the coefficients of a linearly independent
subfamily are written through values of the operator at finitely many points; these
holomorphic coefficients glue with the meromorphic ones. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter Topology
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
  Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The reduction of the continuation of the tested intertwining terms with poles along the
inverted roots (`IntertwiningInvertedRootCuspidalTestContinuationStatement`) to the
inverted-root expansion of the operator (`IntertwiningInvertedRootExpansionStatement`) and the
convergence of the intertwining integral on the inverted-root tube
(`IntertwiningInvertedRootIntegrabilityStatement`). -/
def IntertwiningInvertedRootTubeReductionStatement : Prop :=
  IntertwiningInvertedRootExpansionStatement.{u} →
    IntertwiningInvertedRootIntegrabilityStatement.{u} →
      IntertwiningInvertedRootCuspidalTestContinuationStatement.{u}

/-! ### The inverted-root tube in linear coordinates -/

namespace StandardParabolicFamily

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓕 : StandardParabolicFamily F G)

/-- There are finitely many roots inverted by `n`: they are restrictions of positive relative
roots of the maximal split torus. -/
theorem finite_invertedRoots (J : StandardIndex F G 𝓕.i 𝓕.ν) (n : normalizerPoints 𝓕.i) :
    (𝓕.invertedRoots J n).Finite :=
  ((𝓕.maximalSplit.isSplitSubtorus.1.finite_positiveRelativeRoots 𝓕.i 𝓕.ν).image
    (𝓕.f J ≫ ·)).subset fun _ hβ => by
      obtain ⟨-, χ, hχ, h, -⟩ := hβ
      exact ⟨χ, hχ, h⟩

variable [Fintype (relativeWeylGroup 𝓕.i)] [∀ J, Mono (CommGroupScheme.groupHom (𝓕.f J)).hom.hom.left]

/-- The real linear form `s ↦ B(Re (e s)|_{A_J}, β)` on linear coordinates `e`, whose strict
superlevel sets cut out the inverted-root tube. -/
def invertedRootForm (J : StandardIndex F G 𝓕.i 𝓕.ν) {m : ℕ}
    (e : (Fin m → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P J)) (β : characterLattice (𝓕.A J)) :
    (Fin m → ℂ) →ₗ[ℝ] ℝ :=
  ((𝓕.rootPresentation J).realRootFunctional
    (𝓕.isCompatible J).splitComponent.isCentralSplitTorus.1.1 𝓕.maximalSplit.isSplitSubtorus.1 β).comp
    ((parameterRealPart F (𝓕.P J)).comp (e.restrictScalars ℝ))

/-- In linear coordinates the inverted-root tube is the intersection of the open half-spaces
`R < B(Re (e s)|_{A_J}, β)` over the inverted roots `β`. -/
theorem setOf_isInvertedRootRegular_eq (J : StandardIndex F G 𝓕.i 𝓕.ν)
    (n : normalizerPoints 𝓕.i) (R : ℝ) {m : ℕ}
    (e : (Fin m → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P J)) :
    {s | 𝓕.IsInvertedRootRegular J n R (e s)} =
      ⋂ β : 𝓕.invertedRoots J n, {s | R < 𝓕.invertedRootForm J e β s} := by
  ext s
  simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]
  rfl

/-- The parameters that are `R`-regular for the roots inverted by `n` form an open set in
every linear chart. -/
theorem isOpen_isInvertedRootRegular_inCoordinates (J : StandardIndex F G 𝓕.i 𝓕.ν)
    (n : normalizerPoints 𝓕.i) (R : ℝ) {m : ℕ}
    (e : (Fin m → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P J)) :
    IsOpen {s | 𝓕.IsInvertedRootRegular J n R (e s)} := by
  have : Finite (𝓕.invertedRoots J n) := (𝓕.finite_invertedRoots J n).to_subtype
  rw [𝓕.setOf_isInvertedRootRegular_eq J n R e]
  exact isOpen_iInter_of_finite fun β => isOpen_lt continuous_const
    (𝓕.invertedRootForm J e β).continuous_of_finiteDimensional

/-- The parameters that are `R`-regular for the roots inverted by `n` form a convex set in
every linear chart. -/
theorem convex_isInvertedRootRegular_inCoordinates (J : StandardIndex F G 𝓕.i 𝓕.ν)
    (n : normalizerPoints 𝓕.i) (R : ℝ) {m : ℕ}
    (e : (Fin m → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P J)) :
    Convex ℝ {s | 𝓕.IsInvertedRootRegular J n R (e s)} := by
  rw [𝓕.setOf_isInvertedRootRegular_eq J n R e]
  exact convex_iInter fun β => convex_halfSpace_gt (𝓕.invertedRootForm J e β).isLinear R

/-- A parameter that is regular for all roots of `A_J` in `U_J` is regular for the inverted
ones. -/
theorem isInvertedRootRegular_of_isRegularParameter {J : StandardIndex F G 𝓕.i 𝓕.ν}
    (n : normalizerPoints 𝓕.i) {R : ℝ} {mu : ComplexCharacterParameter F (𝓕.P J)}
    (h : (𝓕.rootPresentation J).IsRegularParameter
      (𝓕.isCompatible J).splitComponent.isCentralSplitTorus.1.1 𝓕.maximalSplit.isSplitSubtorus.1
      R mu) :
    𝓕.IsInvertedRootRegular J n R mu := fun β hβ => h β hβ.1

end StandardParabolicFamily

/-! ### Holomorphy of the operator where the integral converges -/

section Holomorphy

variable {F : Type u} [Field F] [NumberField F]
  {G P U M Q V M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
  [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  [IsClosedImmersion q.hom.hom.left] in
/-- The height power `m_P(g)^{L s}` is entire in linear coordinates `s`. -/
theorem differentiable_heightPower_comp_linearMap (hK : IsIwasawaCompact p K) {m : ℕ}
    (L : (Fin m → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) (g : AdelicGroupPoints F G) :
    Differentiable ℂ fun s => hK.heightPower (L s) g :=
  ((LinearMap.toContinuousLinearMap
    (((complexParameterPairing F P).flip (hK.height g)).comp L)).differentiable).cexp

omit [IsAffineHom G.X.hom] in
/-- On an open set of parameters, given in linear coordinates, where the intertwining integral
converges absolutely at `g`, the intertwining operator at `g` is holomorphic. The norm of the
integrand is convex in the parameter, so the set of convergence is convex, and the integral is
holomorphic on its interior (`differentiableOn_integral_interior_of_convex_norm`). -/
theorem differentiableOn_intertwiningOperator_of_integrable (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) (iU : U ⟶ P) (l : M ⟶ P) (iV : V ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (c : M' ⟶ M) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (hU : IsUnipotent U)
    {φ : AdelicGroupPoints F G → ℂ}
    (hinv : IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ) (hφc : Continuous φ)
    {m : ℕ} (e : (Fin m → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) (g : AdelicGroupPoints F G)
    {S : Set (Fin m → ℂ)} (hS : IsOpen S)
    (hint : ∀ s ∈ S, Integrable (hK.intertwiningIntegrand iU (iV ≫ q) w φ (e s) g)
      (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w))) :
    DifferentiableOn ℂ (fun s => hK.intertwiningOperator hK' iU l iV c π' w φ (e s) g) S := by
  let j := iV ≫ q
  let Γ := intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
  let measure := intertwiningMeasure F p iU j (innerAdelicPoint F G w)
  have hclosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
    hclosed.locallyCompactSpace
  let : PolishSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
    hclosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))
  let f (s : Fin m → ℂ) := hK.intertwiningIntegrand iU j w φ (e s) g
  have hnorm (x : LeftCosetSpace Γ) : ConvexOn ℝ univ (fun s => ‖f s x‖) := by
    let y := (innerAdelicPoint F G w)⁻¹ *
      ((Quotient.out x :
        AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) : AdelicGroupPoints F G) * g
    exact convexOn_norm_mul_cexp_linear (φ y)
      (((complexParameterPairing F P).flip (hK.height y)).comp e)
  have hmeas (s) : AEStronglyMeasurable (f s) measure :=
    (hK.continuous_intertwiningIntegrand iU j w hU hinv hφc (e s) g).aestronglyMeasurable
  have hdiff (x : LeftCosetSpace Γ) : Differentiable ℂ (fun s => f s x) :=
    (differentiable_const _).mul (differentiable_heightPower_comp_linearMap hK e _)
  have hI := differentiableOn_integral_interior_of_convex_norm hdiff hmeas hnorm
  have hSW : S ⊆ interior {s | Integrable (f s) measure} :=
    hS.subset_interior_iff.mpr fun s hs => hint s hs
  exact (differentiable_heightPower_comp_linearMap hK' (-(weylParameter l c π').comp e) g
    ).differentiableOn.mul (hI.mono hSW)

end Holomorphy

/-! ### Gluing and uniqueness of meromorphic functions in coordinates -/

section Gluing

variable {m : ℕ}

/-- A function meromorphic with domain `D` that agrees on `T ∩ D` with a function holomorphic
on the open set `T` glues with it to a function meromorphic with domain `D ∪ T`. -/
theorem isMeromorphicOn_piecewise_of_eqOn {f v : (Fin m → ℂ) → ℂ} {D T : Set (Fin m → ℂ)}
    [DecidablePred (· ∈ T)]
    (hv : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) v D) (hT : IsOpen T) (hf : DifferentiableOn ℂ f T)
    (heq : EqOn f v (T ∩ D)) :
    IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (T.piecewise f v) (D ∪ T) := by
  obtain ⟨hDo, hDd, hvd, hloc⟩ := isMeromorphicOn_iff.mp hv
  have hpD : EqOn (T.piecewise f v) v D := fun x hx => by
    by_cases hxT : x ∈ T
    · rw [Set.piecewise_eq_of_mem _ _ _ hxT]
      exact heq ⟨hxT, hx⟩
    · rw [Set.piecewise_eq_of_notMem _ _ _ hxT]
  have hpT : EqOn (T.piecewise f v) f T := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hdiff : DifferentiableOn ℂ (T.piecewise f v) (D ∪ T) := by
    rintro x (hx | hx)
    · exact (((hvd x hx).differentiableAt (hDo.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hDo.mem_nhds hx) hpD)).differentiableWithinAt
    · exact (((hf x hx).differentiableAt (hT.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hT.mem_nhds hx) hpT)).differentiableWithinAt
  rw [isMeromorphicOn_iff]
  refine ⟨hDo.union hT, hDd.mono subset_union_left, hdiff, fun s₀ => ?_⟩
  obtain ⟨W, hWo, hWc, hsW, g, h, hg, hne, hh, hid⟩ := hloc s₀
  refine ⟨W, hWo, hWc, hsW, g, h, hg, hne, hh, ?_⟩
  have hEq : EqOn (fun s => g s * T.piecewise f v s) h ((D ∪ T) ∩ W ∩ D) := fun s hs => by
    simp only
    rw [hpD hs.2]
    exact hid s ⟨hs.2, hs.1.2⟩
  have hc₁ : ContinuousOn (fun s => g s * T.piecewise f v s) ((D ∪ T) ∩ W) :=
    (hg.continuousOn.mono inter_subset_right).mul (hdiff.continuousOn.mono inter_subset_left)
  have hc₂ : ContinuousOn h ((D ∪ T) ∩ W) := hh.continuousOn.mono inter_subset_right
  exact hEq.of_subset_closure hc₁ hc₂ inter_subset_left
    (fun t ht => ((hDo.union hT).inter hWo).inter_closure ⟨ht, hDd.closure_eq ▸ mem_univ t⟩)

/-- A function holomorphic on a preconnected open set `W` that agrees on a nonempty open subset
with a function meromorphic with domain `D` agrees with it on `W ∩ D`. -/
theorem eqOn_of_meromorphic_of_isPreconnected_inCoordinates
    {f v : (Fin m → ℂ) → ℂ} {W D O : Set (Fin m → ℂ)}
    (hWo : IsOpen W) (hWc : IsPreconnected W) (hf : DifferentiableOn ℂ f W)
    (hv : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) v D)
    (hOo : IsOpen O) (hOne : O.Nonempty) (hOW : O ⊆ W) (heq : EqOn f v O) :
    EqOn f v (W ∩ D) := by
  obtain ⟨hDo, hDd, hvd, hloc⟩ := isMeromorphicOn_iff.mp hv
  have hfden : HasLocalDenominators f W W := by
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo s hs
    refine ⟨Metric.ball s ε, Metric.isOpen_ball, (convex_ball s ε).isPreconnected,
      Metric.mem_ball_self hε, fun _ => 1, f, differentiableOn_const 1,
      ⟨s, Metric.mem_ball_self hε, one_ne_zero⟩, hf.mono hball, fun t _ => one_mul (f t)⟩
  have hvden : HasLocalDenominators v D W := by
    intro s _
    obtain ⟨B, hBo, hBc, hsB, g, h, hg, hne, hh, hid⟩ := hloc s
    exact ⟨B, hBo, hBc.isPreconnected, hsB, g, h, hg, hne, hh, hid⟩
  obtain ⟨s₀, hs₀⟩ := hOne
  exact fun _ hs => eq_of_hasLocalDenominators hWo hWc hWo hDo
    subset_closure (fun t _ => hDd t) hf.continuousOn hvd.continuousOn hfden hvden
    (hOW hs₀) (Filter.eventually_of_mem (hOo.mem_nhds hs₀) fun _ ht _ _ => heq ht) _ hs.1 hs.1 hs.2

end Gluing

/-- An open convex region of absolute convergence containing a sufficiently regular source
region admits the tested expansion. The meromorphic coefficients are glued to holomorphic
coefficients read off from evaluations of the integral on the region. -/
theorem exists_invertedRootCuspidalTestExpansion_on
    (hexp : IntertwiningInvertedRootExpansionStatement.{u})
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓕 : StandardParabolicFamily F G) [Fintype (relativeWeylGroup 𝓕.i)]
    [∀ L, Mono (CommGroupScheme.groupHom (𝓕.f L)).hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F G)}
    (h₀ : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K)
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hLevi : ∀ J : StandardIndex F G 𝓕.i 𝓕.ν, IsMaximalCompactSubgroup F (𝓕.M J)
      (K.comap (AdelicGroupPoints.map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    {I' J : StandardIndex F G 𝓕.i 𝓕.ν} (n : normalizerPoints 𝓕.i)
    (c : 𝓕.M J ⟶ 𝓕.M I') (π : 𝓕.P J ⟶ 𝓕.M J)
    (hW : IsWeylConjugation (𝓕.p I') (𝓕.l I') (𝓕.p J) (𝓕.l J) n.val c)
    (hπ : 𝓕.l J ≫ π = 𝟙 (𝓕.M J))
    (φ' : AdelicGroupPoints F G → ℂ)
    (hφ' : 𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I' φ')
    (Tset : Set (ComplexCharacterParameter F (𝓕.P I'))) (R₁ : ℝ)
    (hTo : ∀ (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (𝓕.P I')),
      IsOpen (e ⁻¹' Tset))
    (hTconv : ∀ (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (𝓕.P I')),
      Convex ℝ (e ⁻¹' Tset))
    (hsource : ∀ mu, (𝓕.rootPresentation I').IsRegularParameter
      (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1
      𝓕.maximalSplit.isSplitSubtorus.1 R₁ mu → mu ∈ Tset)
    (hR₁ : ∀ mu ∈ Tset, ∀ g, Integrable
      ((𝓕.isIwasawaCompact_of_minimal h₀ I').intertwiningIntegrand
        (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu g)
      (intertwiningMeasure F (𝓕.p I') (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J)
        (innerAdelicPoint F G n.val))) :
    ∃ (k : ℕ) (Φ : Fin k → AdelicGroupPoints F G → ℂ)
      (coeff : Fin k → ComplexCharacterParameter F (𝓕.P I') → ℂ)
      (D : Set (ComplexCharacterParameter F (𝓕.P I'))),
      (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) ∧
      (∀ i, HasRootHyperplanePoles
        ((𝓕.rootPresentation I').rootFunctional
          (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1
          𝓕.maximalSplit.isSplitSubtorus.1) (𝓕.invertedRoots I' n) (coeff i) D) ∧
      Tset ⊆ D ∧
      ∀ mu ∈ Tset, ∀ ψ, 𝓕.IsLeviCuspForm (K.comap (ofInfinite F G).toMonoidHom) rho J ψ → ∀ g,
        𝓕.leviPairing J (𝓕.constantTerm J
          ((𝓕.isIwasawaCompact_of_minimal h₀ I').intertwiningIntegral
            (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu)) g ψ =
        ∑ i, coeff i mu * 𝓕.leviPairing J (𝓕.constantTerm J
          ((𝓕.isIwasawaCompact_of_minimal h₀ J).parameterTwist (Φ i)
            (weylParameter (𝓕.l I') c π mu))) g ψ := by
  classical
  obtain ⟨k₀, Φ₀, coeff₀, D, hΦ₀, hmer₀, hpoles₀, R₀, hR₀⟩ :=
    hexp F G 𝓕 K h₀ hKmax hLevi rho hsmooth hrho I' J n c π hW hπ φ' hφ'
  set hK := 𝓕.isIwasawaCompact_of_minimal h₀ I' with hKdef
  set hK' := 𝓕.isIwasawaCompact_of_minimal h₀ J with hK'def
  set hA' := (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1 with hA'def
  set hT := 𝓕.maximalSplit.isSplitSubtorus.1 with hTdef
  set r := 𝓕.rootPresentation I' with hrdef
  let X := ComplexCharacterParameter F (𝓕.P I')
  let Op : X → AdelicGroupPoints F G → ℂ := fun mu g =>
    hK.intertwiningOperator hK' (𝓕.iU I') (𝓕.l I') (𝓕.iU J) c π n.val φ' mu g
  obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv 𝓕.connectedReductive
    (𝓕.isCompatible I').parabolic
  have : FiniteDimensional ℂ X := LinearEquiv.finiteDimensional e
  -- a linearly independent subfamily
  obtain ⟨k, σ, hli, hAexp⟩ := exists_fin_linearIndependent_subfamily Φ₀
  choose A hA using hAexp
  let Φ : Fin k → AdelicGroupPoints F G → ℂ := Φ₀ ∘ σ
  let coeff : Fin k → X → ℂ := fun t x => ∑ j, coeff₀ j x * A j t
  have hexpand : ∀ mu, r.IsRegularParameter hA' hT R₀ mu → ∀ g,
      Op mu g = ∑ t, coeff t mu * Φ t g := fun mu hmu g => by
    rw [show Op mu g = ∑ i, coeff₀ i mu * Φ₀ i g from hR₀ mu hmu g]
    exact sum_mul_eq_sum_of_expansion Φ₀ Φ A hA (fun j => coeff₀ j mu) g
  -- the coefficients through finitely many evaluation points
  choose r' q b hqb using fun t => exists_points_coeff_eq hli t
  let ct : Fin k → X → ℂ := fun t mu => ∑ j, Op mu (q t j) * b t j
  let newc : Fin k → X → ℂ := fun t mu => if mu ∈ Tset then ct t mu else coeff t mu
  have hTc := hTconv m e
  -- Holomorphy of the operator and the evaluated coefficients on the convergence region.
  have hinv : IsLeftInvariantUnder F G (parabolicUnipotentImage F (𝓕.p I') (𝓕.iU I')) φ' :=
    fun x hx g => hφ'.1 x (Subgroup.mem_sup_left hx) g
  have hOpd : ∀ (m' : ℕ) (e' : (Fin m' → ℂ) ≃ₗ[ℂ] X) (g : AdelicGroupPoints F G),
      DifferentiableOn ℂ (fun s => Op (e' s) g) (e' ⁻¹' Tset) := fun m' e' g =>
    differentiableOn_intertwiningOperator_of_integrable hK hK' (𝓕.iU I') (𝓕.l I') (𝓕.iU J) c π
      n.val (𝓕.isUnipotentRadical I').1.isUnipotent hinv hφ'.2.1.1 e'.toLinearMap g (hTo m' e')
      fun s hs => hR₁ (e' s) hs g
  have hctd : ∀ (m' : ℕ) (e' : (Fin m' → ℂ) ≃ₗ[ℂ] X) (t : Fin k),
      DifferentiableOn ℂ (fun s => ct t (e' s)) (e' ⁻¹' Tset) := fun m' e' t =>
    DifferentiableOn.fun_sum fun j _ => (hOpd m' e' (q t j)).mul_const (b t j)
  -- The common source region for the expansion and the integral.
  let O : Set (Fin m → ℂ) := {s | r.IsRegularParameter hA' hT (max R₀ R₁) (e s)}
  have hOo : IsOpen O := r.isOpen_regularParameter_inCoordinates hA' hT _ e
  have hOne : O.Nonempty := r.nonempty_regularParameter_inCoordinates hA' hT _ e
  have hreg₀ : ∀ s ∈ O, r.IsRegularParameter hA' hT R₀ (e s) := fun s hs α hα =>
    (le_max_left R₀ R₁).trans_lt (hs α hα)
  have hOT : O ⊆ e ⁻¹' Tset := fun s hs =>
    hsource (e s) fun α hα => (le_max_right R₀ R₁).trans_lt (hs α hα)
  have hcO : ∀ t, ∀ s ∈ O, coeff t (e s) = ct t (e s) := fun t s hs => by
    rw [hqb t fun t' => coeff t' (e s)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexpand (e s) (hreg₀ s hs) (q t j)]
  -- Extend the expansion by the identity theorem.
  have hTexp : ∀ mu ∈ Tset, ∀ g, Op mu g = ∑ t, ct t mu * Φ t g := by
    intro mu hmu g
    obtain ⟨s₀, hs₀⟩ := hOne
    have h := eqOn_of_isPreconnected_of_eventuallyEq (hOpd m e g)
      (DifferentiableOn.fun_sum fun t _ => (hctd m e t).mul_const (Φ t g)) (hTo m e)
      hTc.isPreconnected (hOT hs₀) (Filter.eventually_of_mem (hOo.mem_nhds hs₀) fun s hs => by
        change Op (e s) g = ∑ t, ct t (e s) * Φ t g
        rw [hexpand (e s) (hreg₀ s hs) g]
        exact Finset.sum_congr rfl fun t _ => by rw [hcO t s hs])
      (show e.symm mu ∈ e ⁻¹' Tset by simpa using hmu)
    simpa using h
  -- meromorphy and poles of the re-expanded coefficients
  have hDod : ∀ _ : Fin k, IsOpenDenseInCoordinates D := fun t =>
    (hmer₀ (σ t)).isOpenDenseInCoordinates
  have hcmer : ∀ t, IsMeromorphicInCoordinatesOn (coeff t) D := fun t =>
    isMeromorphicInCoordinatesOn_sum' Finset.univ (hDod t) fun j _ =>
      (hmer₀ j).mul_const' (hDod t) (A j t)
  have hcpoles : ∀ t, HasRootHyperplanePoles (r.rootFunctional hA' hT) (𝓕.invertedRoots I' n)
      (coeff t) D := fun t =>
    HasRootHyperplanePoles.sum_mul Finset.univ (fun j _ => hpoles₀ j) fun j => A j t
  have hcTD : ∀ t, ∀ mu ∈ Tset ∩ D, ct t mu = coeff t mu := by
    intro t mu hmu
    have h := eqOn_of_meromorphic_of_isPreconnected_inCoordinates (hTo m e) hTc.isPreconnected
      (hctd m e t) ((hcmer t).2 m e) hOo hOne hOT (fun s hs => (hcO t s hs).symm)
    simpa using h (show e.symm mu ∈ e ⁻¹' Tset ∩ e ⁻¹' D by simpa using hmu)
  have hnewpw : ∀ t (m' : ℕ) (e' : (Fin m' → ℂ) ≃ₗ[ℂ] X),
      newc t ∘ e' = (e' ⁻¹' Tset).piecewise (fun s => ct t (e' s)) (coeff t ∘ e') := by
    intro t m' e'
    funext s
    simp only [Function.comp_apply, Set.piecewise, newc, mem_preimage]
  have hnewmer : ∀ t, IsMeromorphicInCoordinatesOn (newc t) (D ∪ Tset) := fun t =>
    ⟨inferInstance, fun m' e' => by
      rw [hnewpw t m' e', preimage_union]
      exact isMeromorphicOn_piecewise_of_eqOn ((hcmer t).2 m' e') (hTo m' e') (hctd m' e' t)
        fun s hs => hcTD t (e' s) ⟨hs.1, hs.2⟩⟩
  have hnewpoles : ∀ t, HasRootHyperplanePoles (r.rootFunctional hA' hT) (𝓕.invertedRoots I' n)
      (newc t) (D ∪ Tset) := fun t =>
    (hcpoles t).of_eqOn_of_isMeromorphicInCoordinatesOn subset_union_left
      (fun m' e' => ((hDod t) m' e').2) (hnewmer t) fun x hx => by
        by_cases hxT : x ∈ Tset
        · simp only [newc, ite_eq_left hxT]
          exact (hcTD t x ⟨hxT, hx⟩).symm
        · simp only [newc, ite_eq_right hxT]
  refine ⟨k, Φ, newc, D ∪ Tset, hnewmer, hnewpoles, subset_union_right, ?_⟩
  -- The tested identity on the convergence region.
  intro mu hmu ψ hψ g
  set lam := weylParameter (𝓕.l I') c π mu with hlam
  have hII : hK.intertwiningIntegral (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu =
      hK'.parameterTwist (fun x => ∑ t, ct t mu * Φ t x) lam := by
    funext x
    have h1 := hTexp mu hmu x
    have hone : hK'.heightPower (-lam) x * hK'.heightPower lam x = 1 := by
      simp [IsIwasawaCompact.heightPower, ← Complex.exp_add]
    rw [IsIwasawaCompact.parameterTwist, ← h1]
    change _ = hK'.heightPower (-lam) x *
      hK.intertwiningIntegral (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu x * hK'.heightPower lam x
    rw [mul_right_comm, hone, one_mul]
  have hψc : Continuous ψ := hψ.1.2.1.1
  have hψi : IsLeftInvariantUnder F (𝓕.M J) (rationalSubgroup F (𝓕.M J)) ψ := hψ.1.1
  have hmaj := leviCuspFormPairingMajorant F G 𝓕 K hKmax h₀ hLevi rho hrho J ψ hψ
  have hdom : ∀ t, Φ t ∈ 𝓕.leviPairingDomain J ψ := fun t =>
    𝓕.mem_leviPairingDomain_of_isAutomorphicOn_of_majorant J rho hsmooth _ (hΦ₀ (σ t)) hψc hψi
      hmaj
  calc 𝓕.leviPairing J (𝓕.constantTerm J
        (hK.intertwiningIntegral (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu)) g ψ
      = 𝓕.leviPairing J
          (hK.intertwiningIntegral (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu) g ψ := by
        rw [𝓕.constantTerm_intertwiningIntegral hK n.val hinv mu]
    _ = 𝓕.leviPairing J (hK'.parameterTwist (fun x => ∑ t, ct t mu * Φ t x) lam) g ψ := by
        rw [hII]
    _ = hK'.heightPower lam g * ∑ t, ct t mu * 𝓕.leviPairing J (Φ t) g ψ := by
        rw [𝓕.leviPairing_parameterTwist J hK',
          𝓕.leviPairing_finsetSum J Finset.univ _ Φ g ψ fun t _ => hdom t g]
    _ = ∑ t, newc t mu * 𝓕.leviPairing J
          (𝓕.constantTerm J (hK'.parameterTwist (Φ t) lam)) g ψ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show newc t mu = ct t mu from ite_eq_left hmu,
          𝓕.leviPairing_constantTerm_parameterTwist J J hK' le_rfl,
          𝓕.constantTerm_eq_self_of_automorphicOn J (f := Φ t) (hΦ₀ (σ t))]
        ring

/-- Apply the tested expansion on an open convex convergence region to the tube of
parameters regular for the inverted roots. -/
theorem intertwiningInvertedRootTubeReduction :
    IntertwiningInvertedRootTubeReductionStatement.{u} := by
  intro hexp hint F _ _ G _ _ _ 𝓕 _ _ K h₀ hKmax hLevi N d rho hsmooth hrho I' J n c π hW hπ
    φ' hφ'
  obtain ⟨R₁, hR₁⟩ := hint F G 𝓕 K h₀ hKmax hLevi rho hsmooth hrho I' J n c hW φ' hφ'
  let Tset := {mu | 𝓕.IsInvertedRootRegular I' n R₁ mu}
  obtain ⟨k, Φ, coeff, D, hmer, hpoles, hD, hagree⟩ :=
    exists_invertedRootCuspidalTestExpansion_on hexp 𝓕 h₀ hKmax hLevi rho hsmooth hrho n c π
      hW hπ φ' hφ' Tset R₁
      (fun _ e => 𝓕.isOpen_isInvertedRootRegular_inCoordinates I' n R₁ e.toLinearMap)
      (fun _ e => 𝓕.convex_isInvertedRootRegular_inCoordinates I' n R₁ e.toLinearMap)
      (fun _ h => 𝓕.isInvertedRootRegular_of_isRegularParameter n h) hR₁
  exact ⟨k, Φ, coeff, D, hmer, hpoles, R₁, fun _ h => hD h, hagree⟩

end Langlands.Global
