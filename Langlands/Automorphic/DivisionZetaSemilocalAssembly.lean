import Langlands.Automorphic.DivisionMemberSphericalOccurrence
import Langlands.Automorphic.DivisionMemberZetaPairConstruction
import Langlands.Automorphic.DivisionOutsideComponentsSemilocalZetaComparisonStatement
import Langlands.Automorphic.DivisionZetaDirectTestNonzero
import Langlands.Automorphic.DivisionZetaFactorizedComparison
import Langlands.Automorphic.DivisionZetaMemberCoefficientProduct
import Langlands.Automorphic.DivisionZetaTestProduct
import Langlands.TraceFormula.FiniteAlgebraIntegralSplitTail

/-! # Semilocal division zeta comparison from the global equation and local analytic data -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.HeckeFunctionalEquation Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.GodementJacquet.SimpleAlgebra Langlands.TraceFormula
open Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.L2Factorization Langlands.Automorphic.DivisionZeta Langlands.RankinSelberg

/-- The semilocal comparison follows from the global equation and the two local
continuation statements for nonsplit models. -/
def DivisionZetaSemilocalAssemblyStatement : Prop :=
  DivisionGlobalZetaFunctionalEquationStatement →
  NonsplitAbsolutelyCuspidalZetaDataStatement →
  IdempotentInductionZetaDataStatement →
  DivisionOutsideComponentsSemilocalZetaComparisonStatement

section Assembly

variable {F : Type} [Field F] [NumberField F] {A : Type} [Ring A] [Algebra F A]
  [FiniteDimensional F A]

local notation:max "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation:max "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)

private local instance assemblyAlgebraTop (p : FinitePlace F) :
    TopologicalSpace (FiniteCompletion F p ⊗[F] A) :=
  moduleTopology (FiniteCompletion F p) (FiniteCompletion F p ⊗[F] A)

private local instance assemblyModuleTop (p : FinitePlace F) :
    IsModuleTopology (FiniteCompletion F p) (FiniteCompletion F p ⊗[F] A) := ⟨rfl⟩

private local instance assemblyAlgebraBorel (p : FinitePlace F) :
    MeasurableSpace (FiniteCompletion F p ⊗[F] A) := placeBorel p

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

private local instance assemblyUnitsAffine {k₀ C₀ : Type} [Field k₀] [Ring C₀] [Algebra k₀ C₀]
    {n : ℕ} (b : Module.Basis (Fin n) k₀ C₀) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

private local instance assemblyUnitsSmooth {k₀ C₀ : Type} [Field k₀] [Ring C₀] [Algebra k₀ C₀]
    {n : ℕ} (b : Module.Basis (Fin n) k₀ C₀) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

private local instance assemblyPointTotallyDisconnected (p : FinitePlace F) :
    TotallyDisconnectedSpace (PlaceGroupPoints F G (Sum.inr p)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

set_option maxHeartbeats 2000000 in
/-- At a place outside the exceptional set the two local occurrences are equivalent and have
fixed lines for the integral level of any split chart. -/
private theorem assembly_spherical (r : ℕ) (hG : IsConnectedReductive G)
    (Ω : Finset (FinitePlace F))
    (s : ∀ p : FinitePlace F, p ∉ Ω →
      (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
    (χ : ∀ p : FinitePlace F, p ∉ Ω →
      (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (T₂ : Fin 2 → Submodule ℂ L₂) [∀ i, CompleteSpace (T₂ i)]
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i))
    (hmem₂ : ∀ i, IsOutsideComponentsMember hG Ω s χ σ (T₂ i))
    (O : ∀ (i : Fin 2) (p : FinitePlace F), DivisionZetaFiniteOccurrence hG (T₂ i) (hT i) p)
    (p : FinitePlace F) (hpΩ : p ∉ Ω)
    (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
    (J : OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hJ : J = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r t) :
    Nonempty ((O 0 p).model.Equiv (O 1 p).model) ∧
      ∀ i : Fin 2, Module.finrank ℂ (fixedVectors (O i p).model J.toSubgroup) = 1 := by
  subst hJ
  obtain ⟨hEq, hline⟩ := divisionMemberSphericalOccurrence hG (s p hpΩ) (χ p hpΩ)
    (T₂ 0) (T₂ 1) (hT 0) (hT 1) ((hmem₂ 0).2.1 p hpΩ) ((hmem₂ 1).2.1 p hpΩ)
    (O 0 p).V (O 1 p).V (O 0 p).model (O 1 p).model
    (O 0 p).admissible (O 1 p).admissible (O 0 p).irreducible (O 1 p).irreducible
    (O 0 p).inclusion (O 1 p).inclusion (O 0 p).inclusion_ne_zero (O 1 p).inclusion_ne_zero
    (O 0 p).intertwines (O 1 p).intertwines
  refine ⟨hEq, fun i => ?_⟩
  fin_cases i
  · exact (hline t).1
  · exact (hline t).2

set_option maxHeartbeats 2000000 in
/-- Equivalent occurrences with normalized rank-one operators given by the same normalized
compact-open average have the same local coefficient. -/
private theorem assembly_match (hG : IsConnectedReductive G)
    (T₂ : Fin 2 → Submodule ℂ L₂) [∀ i, CompleteSpace (T₂ i)]
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i))
    (O : ∀ (i : Fin 2) (p : FinitePlace F), DivisionZetaFiniteOccurrence hG (T₂ i) (hT i) p)
    (p : FinitePlace F) (U : OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hUc : IsCompact (U : Set (PlaceGroupPoints F G (.inr p))))
    (heqv : Nonempty ((O 0 p).model.Equiv (O 1 p).model))
    (ℓ : ∀ i, Module.Dual ℂ (O i p).V) (w : ∀ i, (O i p).V) (hℓw : ∀ i, ℓ i (w i) = 1)
    (hHecke : ∀ i, (ℓ i).smulRight (w i) =
      Hecke.heckeAction (Measure.haar : Measure (PlaceGroupPoints F G (.inr p))) (O i p).model
        (O i p).admissible.1
        (Hecke.HeckeAlgebra.normalizedIndicator
          (Measure.haar : Measure (PlaceGroupPoints F G (.inr p))) U hUc)) :
    (fun g : PlaceGroupPoints F G (.inr p) => ℓ 0 ((O 0 p).model g (w 0))) =
      fun g => ℓ 1 ((O 1 p).model g (w 1)) :=
  heqv.elim fun eqv => funext fun g =>
    sphericalCoefficientTransport (Measure.haar : Measure (PlaceGroupPoints F G (.inr p))) U hUc
      (O 0 p).admissible.1 (O 1 p).admissible.1 eqv (ℓ 0) (w 0) (ℓ 1) (w 1) (hℓw 0) (hℓw 1)
      (hHecke 0) (hHecke 1) g

set_option maxHeartbeats 2000000 in
/-- A normalized coefficient whose rank-one operator is the normalized average over a level
is one on that level. -/
private theorem assembly_unit_level (hG : IsConnectedReductive G)
    (T₂ : Fin 2 → Submodule ℂ L₂) [∀ i, CompleteSpace (T₂ i)]
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i))
    (O : ∀ (i : Fin 2) (p : FinitePlace F), DivisionZetaFiniteOccurrence hG (T₂ i) (hT i) p)
    (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hUc : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
    (S : Finset (FinitePlace F)) (i : Fin 2)
    (ℓ : ∀ p, Module.Dual ℂ (O i p).V) (w : ∀ p, (O i p).V) (hℓw : ∀ p, ℓ p (w p) = 1)
    (hHecke : ∀ p, p ∉ S → (ℓ p).smulRight (w p) =
      Hecke.heckeAction (Measure.haar : Measure (PlaceGroupPoints F G (.inr p))) (O i p).model
        (O i p).admissible.1
        (Hecke.HeckeAlgebra.normalizedIndicator
          (Measure.haar : Measure (PlaceGroupPoints F G (.inr p))) (U p) (hUc p)))
    (p : FinitePlace F) (hp : p ∉ S) (g : PlaceGroupPoints F G (.inr p)) (hg : g ∈ U p) :
    ℓ p ((O i p).model g (w p)) = 1 :=
  unitLevel_coefficient_one U hUc (fun _ => Measure.haar) (fun q => (O i q).admissible) ℓ w hℓw
    p (hHecke p hp) hg

/-- The finite unit chart and the tensor-unit coordinates give the same local value. -/
private theorem assembly_unitChart_val [Algebra.IsCentral F A] [IsSimpleRing A]
    (p : FinitePlace F) (g : PlaceGroupPoints F G (.inr p)) :
    (finiteUnitChart F A p g).val = finiteZetaLocalValue F A p g := rfl

/-- The finite unit chart and the member unit chart give the same local value. -/
private theorem assembly_placeUnitChart_val [Algebra.IsCentral F A] [IsSimpleRing A]
    (p : FinitePlace F) (g : PlaceGroupPoints F G (.inr p)) :
    (placeUnitChart (A := A) p g).val = (finiteUnitChart F A p g).val := rfl

/-- Reading the extended rank-one function through the finite unit chart gives the matrix
coefficient. -/
private theorem assembly_eval [Algebra.IsCentral F A] [IsSimpleRing A] (p : FinitePlace F)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V) (ℓ : Module.Dual ℂ V) (w : V)
    (g : PlaceGroupPoints F G (.inr p)) :
    memberRankOneZetaCoefficient p ρ ℓ w (finiteUnitChart F A p g).val = ℓ (ρ g w) := by
  have h : (placeUnitChart p).symm (finiteUnitChart F A p g) = g := by
    rw [← placeChart_refl_symm_apply]
    exact ContinuousMulEquiv.symm_apply_apply _ g
  rw [memberRankOneZetaCoefficient_unit, h]

/-- The same reading at the inverse of a chart value. -/
private theorem assembly_eval_inv [Algebra.IsCentral F A] [IsSimpleRing A] (p : FinitePlace F)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V) (ℓ : Module.Dual ℂ V) (w : V)
    (g : PlaceGroupPoints F G (.inr p)) :
    memberRankOneZetaCoefficient p ρ ℓ w (Ring.inverse (finiteUnitChart F A p g).val) =
      ℓ (ρ g⁻¹ w) := by
  rw [Ring.inverse_unit, ← map_inv (finiteUnitChart F A p) g, assembly_eval]

/-- The extended rank-one function vanishes at the inverse of a nonunit. -/
private theorem assembly_inverse_zero [Algebra.IsCentral F A] [IsSimpleRing A]
    (p : FinitePlace F) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V) (ℓ : Module.Dual ℂ V) (w : V)
    (u : FiniteCompletion F p ⊗[F] A) (hu : ¬IsUnit u) :
    memberRankOneZetaCoefficient p ρ ℓ w (Ring.inverse u) = 0 := by
  let : IsSimpleRing (FiniteCompletion F p ⊗[F] A) :=
    isSimpleRing_baseChange F A (FiniteCompletion F p)
  rw [Ring.inverse_non_unit _ hu]
  exact memberRankOneZetaCoefficient_nonunit p ρ ℓ w not_isUnit_zero

/-- A normalized matrix coefficient is one at the identity. -/
private theorem assembly_coeff_one {Γ V : Type} [Monoid Γ] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Γ V) (ℓ : Module.Dual ℂ V) (w : V) (h : ℓ w = 1) :
    ℓ (ρ 1 w) = 1 := by
  simp only [map_one, Module.End.one_apply]
  exact h

omit [NumberField F] in
/-- A nonzero irreducible representation has a unit vector. -/
private theorem assembly_unit_vector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (hσ : Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤) :
    ∃ v : H, ‖v‖ = 1 := by
  obtain ⟨v₀, _, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ.2.1
  refine ⟨((‖v₀‖ : ℂ)⁻¹) • v₀, ?_⟩
  simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg v₀)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)

omit [NumberField F] in
/-- The diagonal coefficient of a unit vector is one at the identity. -/
private theorem assembly_alpha_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H) (v : H) (hv : ‖v‖ = 1) :
    inner ℂ v (σ 1 v) = (1 : ℂ) := by
  simp [map_one, inner_self_eq_norm_sq_to_K, hv]

/-- The archimedean embedding intertwines with the bounded right action. -/
private theorem assembly_intertwining (hG : IsConnectedReductive G) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H) (j : H →ₗᵢ[ℂ] L₂)
    (hj : ∀ (g : InfiniteAdelicGroupPoints F G) (z : H), j (σ g z) =
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
        (ofInfinite F G g) (j z))
    (g : InfiniteAdelicGroupPoints F G) (z : H) :
    j (σ g z) = Rb F G hG (ofInfinite F G g) (j z) := by
  rw [hj g z, canonicalL2BoundedRightAction_apply hG]

/-- The diagonal archimedean coefficient is continuous. -/
private theorem assembly_alpha_continuous (hG : IsConnectedReductive G) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H) (j : H →ₗᵢ[ℂ] L₂)
    (hj : ∀ (g : InfiniteAdelicGroupPoints F G) (z : H),
      j (σ g z) = Rb F G hG (ofInfinite F G g) (j z)) (v : H) :
    Continuous fun a : InfiniteAdelicGroupPoints F G => inner ℂ v (σ a v) := by
  have h : (fun a : InfiniteAdelicGroupPoints F G => inner ℂ v (σ a v)) =
      fun a => inner ℂ (j v) (Rb F G hG (ofInfinite F G a) (j v)) := by
    funext a
    rw [← hj a v, LinearIsometry.inner_map_map]
  rw [h]
  exact continuous_const.inner ((continuous_Rb F G hG (j v)).comp (ofInfinite F G).continuous)

/-- The global coefficient read through the bounded right action. -/
private theorem assembly_coefficient_product (hG : IsConnectedReductive G) (u₁ u₂ : L₂)
    (c : ∀ p : FinitePlace F, PlaceGroupPoints F G (.inr p) → ℂ)
    (α : InfiniteAdelicGroupPoints F G → ℂ)
    (h : ∀ a : AdelicGroupPoints F G, inner ℂ u₂ (Rb F G hG a u₁) =
      (∏ᶠ p, c p (atPlace F G (.inr p) a)) * α (infinite F G a))
    (a : AdelicGroupPoints F G) :
    coefficient F A hG u₁ u₂ a = adelicCoefficientProduct F G c α a := by
  have h₁ : coefficient F A hG u₁ u₂ a = inner ℂ u₂ (Rb F G hG a u₁) := rfl
  rw [h₁, h a]
  rfl

/-- The global coefficient is continuous. -/
private theorem assembly_coefficient_continuous (hG : IsConnectedReductive G) (u₁ u₂ : L₂) :
    Continuous (coefficient F A hG u₁ u₂) := by
  have h : coefficient F A hG u₁ u₂ = fun a => inner ℂ u₂ (Rb F G hG a u₁) := rfl
  rw [h]
  exact continuous_const.inner (continuous_Rb F G hG u₁)

/-- Coefficients equal to one on almost all integral levels have finite support. -/
private theorem assembly_finite (S : Finset (FinitePlace F))
    (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hev : ∀ a : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) a ∈ U p)
    (c : ∀ p : FinitePlace F, PlaceGroupPoints F G (.inr p) → ℂ)
    (hunit : ∀ p, p ∉ S → ∀ g ∈ U p, c p g = 1) (a : AdelicGroupPoints F G) :
    Function.HasFiniteMulSupport (fun p => c p (atPlace F G (.inr p) a)) := by
  have h : ∀ᶠ p : FinitePlace F in cofinite, c p (atPlace F G (.inr p) a) = 1 := by
    filter_upwards [hev a, S.eventually_cofinite_notMem] with p hp hpS
    exact hunit p hpS _ hp
  exact eventually_cofinite.mp h

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
/-- A summand of `L²` for a group scheme has a nonzero tail projection. -/
private theorem assembly_tail_exists {G' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G'.X.left] [LocallyOfFiniteType G'.X.hom]
    [∀ p : FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G' (.inr p))]
    (hG : IsConnectedReductive G')
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G'))) [CompleteSpace T]
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G' centralSplitTorusCharacter hG) T)
    (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G' (.inr p)))
    (hUc : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G' (.inr p))))
    (hint : IsUniformlyIntegral F G' (extendFinite F G' fun p => (U p).toSubgroup)) :
    ∃ Q : Finset (FinitePlace F),
      tailProjection U (restrictAction (Rb F G' hG) T (summand_invariant F G' hG T hT)) Q ≠ 0 := by
  let π := restrictAction (Rb F G' hG) T (summand_invariant F G' hG T hT)
  have hπn : ∀ a (x : T), ‖π a x‖ = ‖x‖ := fun a x => by
    change ‖(π a x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G'))‖ =
      ‖(x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G'))‖
    exact norm_Rb F G' hG a x.1
  have hπc : ∀ x : T, Continuous fun a : AdelicGroupPoints F G' => π a x := fun x =>
    continuous_induced_rng.2
      (continuous_Rb F G' hG (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G')))
  obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff T).mp hT.2.1
  exact exists_tailProjection_ne_zero U π hUc hint hπn hπc
    (x := ⟨x, hxT⟩) fun h => hx0 (congrArg Subtype.val h)

set_option maxHeartbeats 1000000 in
/-- Enlarging the set of places keeps a tail projection nonzero. -/
private theorem assembly_tail_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
    (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    {Q S : Finset (FinitePlace F)} (hQS : Q ⊆ S) (hQ : tailProjection U π Q ≠ 0) :
    tailProjection U π S ≠ 0 := fun hz =>
  hQ ((tailProjection_comp_of_subset U (π := π) hQS).symm.trans
    ((congrArg (fun f : E →L[ℂ] E => f ∘L tailProjection U π Q) hz).trans
      (ContinuousLinearMap.zero_comp _)))

set_option maxHeartbeats 2000000 in
/-- The finite block: the exceptional places, the character support, the places where the
integral levels do not match the scalar basis, and places giving nonzero tail projections. -/
private theorem assembly_setup [IsSimpleRing A] (r : ℕ) (hG : IsConnectedReductive G)
    (Ω : Finset (FinitePlace F))
    (s : ∀ p : FinitePlace F, p ∉ Ω →
      (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
    (T₂ : Fin 2 → Submodule ℂ L₂) [∀ i, CompleteSpace (T₂ i)]
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i)) :
    ∃ (S : Finset (FinitePlace F))
      (t : ∀ p : FinitePlace F, p ∉ S →
        (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
          Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
      (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
      Ω ⊆ S ∧ standardGlobalAdditiveSupport F ⊆ S ∧
      (∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p)))) ∧
      IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup) ∧
      (∀ a : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
        atPlace F G (.inr p) a ∈ U p) ∧
      (∀ p (hp : p ∉ S),
        U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp)) ∧
      (∀ p (hp : p ∉ S) (x : FiniteCompletion F p ⊗[F] A),
        t p hp x ∈ (p.adicCompletionIntegers F).matrix ↔
          ∀ j, ((Module.finBasis F A).baseChange (FiniteCompletion F p)).repr x j ∈
            p.adicCompletionIntegers F) ∧
      ∀ i, tailProjection U
        (restrictAction (Rb F G hG) (T₂ i) (summand_invariant F G hG (T₂ i) (hT i))) S ≠ 0 := by
  classical
  obtain ⟨S₀, t₀, U, hΩ₀, hUc, hint, hev, hU₀, ht₀⟩ := finiteAlgebraIntegralSplitTail F A r Ω s
  choose Q hQ using fun i : Fin 2 => assembly_tail_exists hG (T₂ i) (hT i) U hUc hint
  have hS₀ : S₀ ⊆ (S₀ ∪ standardGlobalAdditiveSupport F) ∪ Finset.univ.biUnion Q :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨(S₀ ∪ standardGlobalAdditiveSupport F) ∪ Finset.univ.biUnion Q,
    fun p hp => t₀ p fun h => hp (hS₀ h), U, hΩ₀.trans hS₀,
    Finset.subset_union_right.trans Finset.subset_union_left, hUc, hint, hev,
    fun p hp => hU₀ p fun h => hp (hS₀ h), fun p hp x => ht₀ p (fun h => hp (hS₀ h)) x,
    fun i => assembly_tail_mono
      (restrictAction (Rb F G hG) (T₂ i) (summand_invariant F G hG (T₂ i) (hT i))) U ?_ (hQ i)⟩
  intro p hp
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)

set_option maxHeartbeats 2000000 in
/-- At each finite place, a normalized rank-one coefficient of a local occurrence has a
compact-open direct test with nonzero zeta value and a continued Fourier dual, and this pair
is a member zeta pair of the summand. -/
private theorem assembly_local_pair [Algebra.IsCentral F A] [IsSimpleRing A]
    (hCusp : NonsplitAbsolutelyCuspidalZetaDataStatement)
    (hInd : IdempotentInductionZetaDataStatement) (r : ℕ) (hn : reducedDegree F A = r + 1)
    (hG : IsConnectedReductive G) (T : Submodule ℂ L₂) [CompleteSpace T]
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) T)
    (p : FinitePlace F) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V) (hρ : IsAdmissible ρ)
    (hirr : ρ.IsIrreducible) (j : V →ₗ[ℂ] T) (hj₀ : j ≠ 0)
    (hj : ∀ g v, j (ρ g v) = restrictAction (Rb F G hG) T (summand_invariant F G hG T hT)
      (ofPlace F G (.inr p) g) (j v))
    (ℓ : Module.Dual ℂ V) (w : V) (hℓw : ℓ w = 1)
    (hRank : IsSmoothFiniteRank ρ (ℓ.smulRight w)) :
    ∃ (W : Set (FiniteCompletion F p ⊗[F] A))
      (φ : SchwartzBruhat (FiniteCompletion F p ⊗[F] A)) (R Rd : RatFunc ℂ),
      (IsCompact W ∧ IsOpen W ∧ 1 ∈ W ∧ ∀ u ∈ W, IsUnit u) ∧
      (∀ g : PlaceGroupPoints F G (.inr p), finiteZetaLocalValue F A p g ∈ W →
        ℓ (ρ g w) = 1 ∧ finiteReducedNormAbs F A p g = 1) ∧
      (φ : FiniteCompletion F p ⊗[F] A → ℂ) = W.indicator (fun _ => 1) ∧ R ≠ 0 ∧
      HasShiftedSimpleZetaValue (CompletionPadic.topologicalData p).residueCardinality
        (CompletionPadic.topologicalData p).normalizedAbs (reducedDegree F A)
        (finiteZetaAddHaar F A p) φ (memberRankOneZetaCoefficient p ρ ℓ w) R ∧
      HasShiftedSimpleZetaValue (CompletionPadic.topologicalData p).residueCardinality
        (CompletionPadic.topologicalData p).normalizedAbs (reducedDegree F A)
        (finiteZetaAddHaar F A p)
        (simpleFourier (finiteZetaCharacter F p) (reducedDegree F A) (finiteZetaAddHaar F A p) φ)
        (fun u => memberRankOneZetaCoefficient p ρ ℓ w (Ring.inverse u)) Rd ∧
      IsMemberZetaPair hG p (finiteZetaCharacter F p) (r + 1) T (finiteZetaAddHaar F A p) R Rd := by
  have hlocal := memberRankOneZetaCoefficient_local p ρ ℓ w hℓw hRank
  obtain ⟨W, φ, R, Rd, hWc, hWo, hW₁, hWspec, hφ, hRne, hR, hRd⟩ :=
    exists_finiteZeta_test_pair F A p hCusp hInd
      (ρ.comp (memberZetaUnitChart (A := A) p).symm.toMonoidHom)
      (UnitaryOccurrence.isAdmissible_comp (memberZetaUnitChart (A := A) p).symm hρ)
      (UnitaryOccurrence.isIrreducible_comp (memberZetaUnitChart (A := A) p).symm.toMulEquiv
        hirr)
      (memberRankOneZetaCoefficient p ρ ℓ w) hlocal.1 hlocal.2
  have hmem := divisionMemberRankOneZetaCoefficient p ρ ℓ w hG T hT hρ
    hirr hℓw hRank j hj₀ hj
  refine ⟨W, φ, R, Rd, ⟨hWc, hWo, hW₁, fun u hu => (hWspec u hu).1⟩, fun g hg => ?_, hφ, hRne,
    hR, hRd, ?_⟩
  · have hx := hWspec _ hg
    refine ⟨?_, finiteReducedNormAbs_eq_one_of_regularDet F A p g hx.2.2⟩
    rw [← assembly_eval p ρ ℓ w g, assembly_unitChart_val]
    exact hx.2.1
  · rw [← hn]
    unfold IsMemberZetaPair
    exact ⟨φ, _, hmem, hR, hRd⟩

/-- Changing the chart in a finite product of local values. -/
private theorem assembly_prod_chart [Algebra.IsCentral F A] [IsSimpleRing A]
    (S : Finset (FinitePlace F)) (h : ∀ p : S, FiniteCompletion F p.val ⊗[F] A → ℂ)
    (z : ∀ p : S, PlaceGroupPoints F G (.inr p.val)) :
    (∏ p : S, h p (placeUnitChart (A := A) p.val (z p)).val) =
      ∏ p : S, h p (finiteUnitChart F A p.val (z p)).val :=
  Finset.prod_congr rfl fun p _ => congrArg (h p) (assembly_placeUnitChart_val p.val (z p))

set_option maxHeartbeats 1000000 in
/-- The test, its Fourier transform and the coefficient on a point of the finite block times
the complement. -/
private theorem assembly_point [Algebra.IsCentral F A] [IsSimpleRing A]
    (hG : IsConnectedReductive G) (S : Finset (FinitePlace F))
    (c : ∀ p : FinitePlace F, PlaceGroupPoints F G (.inr p) → ℂ)
    (α : InfiniteAdelicGroupPoints F G → ℂ) (hc₁ : ∀ p, c p 1 = 1)
    (hfin : ∀ a : AdelicGroupPoints F G,
      Function.HasFiniteMulSupport (fun p => c p (atPlace F G (.inr p) a)))
    (u₁ u₂ : L₂) (hF : ∀ a, coefficient F A hG u₁ u₂ a = adelicCoefficientProduct F G c α a)
    (b : finiteFactorComplement F G (finitePlaceSelection F S) → ℂ)
    (hb : ∀ k : finiteFactorComplement F G (finitePlaceSelection F S),
      adelicCoefficientProduct F G c α k.val = b k)
    (fB : ∀ p : FinitePlace F, FiniteCompletion F p ⊗[F] A → ℂ)
    (hEval : ∀ p (g : PlaceGroupPoints F G (.inr p)), fB p (finiteUnitChart F A p g).val = c p g)
    (hEvalD : ∀ p (g : PlaceGroupPoints F G (.inr p)),
      fB p (Ring.inverse (finiteUnitChart F A p g).val) = c p g⁻¹)
    (φ : ∀ p : FinitePlace F, FiniteCompletion F p ⊗[F] A → ℂ)
    (Φ : AdelicAlgebra F A → ℂ) (a ad : finiteFactorComplement F G (finitePlaceSelection F S) → ℂ)
    (z : ∀ p : S, PlaceGroupPoints F G (.inr p.val))
    (k : finiteFactorComplement F G (finitePlaceSelection F S))
    (hΦpt : Φ (adelicUnitEquiv F A
          (insertFiniteFactors F G (finitePlaceSelection F S) z * k.val)).val =
        (∏ p : S, φ p.val (placeUnitChart (A := A) p.val (z p)).val) * a k ∧
      fourier F A Φ (adelicUnitEquiv F A
          (insertFiniteFactors F G (finitePlaceSelection F S) z * k.val)).val =
        (∏ p : S, simpleFourier (finiteZetaCharacter F p.val) (reducedDegree F A)
          (finiteZetaAddHaar F A p.val) (φ p.val) (placeUnitChart (A := A) p.val (z p)).val) *
          ad k) :
    Φ (adelicUnitEquiv F A (insertFiniteFactors F G (finitePlaceSelection F S) z * k.val)).val =
        (∏ p : S, φ p.val (finiteUnitChart F A p.val (z p)).val) * a k ∧
      fourier F A Φ (adelicUnitEquiv F A
          (insertFiniteFactors F G (finitePlaceSelection F S) z * k.val)).val =
        (∏ p : S, simpleFourier (finiteZetaCharacter F p.val) (reducedDegree F A)
          (finiteZetaAddHaar F A p.val) (φ p.val) (finiteUnitChart F A p.val (z p)).val) * ad k ∧
      coefficient F A hG u₁ u₂ (insertFiniteFactors F G (finitePlaceSelection F S) z * k.val) =
        (∏ p : S, fB p.val (finiteUnitChart F A p.val (z p)).val) * b k ∧
      coefficient F A hG u₁ u₂ (insertFiniteFactors F G (finitePlaceSelection F S) z * k.val)⁻¹ =
        (∏ p : S, fB p.val (Ring.inverse (finiteUnitChart F A p.val (z p)).val)) * b k⁻¹ := by
  refine ⟨hΦpt.1.trans (congrArg (· * a k) (assembly_prod_chart S (fun p => φ p.val) z)),
    hΦpt.2.trans (congrArg (· * ad k) (assembly_prod_chart S
      (fun p => simpleFourier (finiteZetaCharacter F p.val) (reducedDegree F A)
        (finiteZetaAddHaar F A p.val) (φ p.val)) z)), ?_, ?_⟩
  · rw [hF, adelicCoefficientProduct_insert F G S c α hc₁ hfin, hb]
    simp only [hEval]
  · rw [hF, adelicCoefficientProduct_insert_inv F G S c α hc₁ hfin, hb]
    simp only [hEvalD]

set_option maxHeartbeats 4000000 in
/-- The comparison of the two reflected global equations for prescribed factorized
coefficients and compact-open local tests on the finite block. -/
private theorem assembly_core [Algebra.IsCentral F A] [IsSimpleRing A] [Nontrivial A]
    (hFE : DivisionGlobalZetaFunctionalEquationStatement)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (hG : IsConnectedReductive G) (r : ℕ)
    (S : Finset (FinitePlace F)) (hStd : standardGlobalAdditiveSupport F ⊆ S)
    (t : ∀ p : FinitePlace F, p ∉ S →
      (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
    (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hUc : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) a ∈ U p)
    (hU : ∀ p (hp : p ∉ S),
      U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp))
    (ht : ∀ p (hp : p ∉ S) (x : FiniteCompletion F p ⊗[F] A),
      t p hp x ∈ (p.adicCompletionIntegers F).matrix ↔
        ∀ j, ((Module.finBasis F A).baseChange (FiniteCompletion F p)).repr x j ∈
          p.adicCompletionIntegers F)
    (T₂ : Fin 2 → Submodule ℂ L₂)
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i))
    (x y : ∀ i, T₂ i)
    (c : Fin 2 → ∀ p : FinitePlace F, PlaceGroupPoints F G (.inr p) → ℂ)
    (α : InfiniteAdelicGroupPoints F G → ℂ) (hα : Continuous α) (hα₁ : α 1 = 1)
    (hc₁ : ∀ i p, c i p 1 = 1)
    (hunit : ∀ i p, p ∉ S → ∀ g ∈ U p, c i p g = 1)
    (hmatch : ∀ p, p ∉ S → c 0 p = c 1 p)
    (hF : ∀ i a, coefficient F A hG (x i : L₂) (y i : L₂) a =
      adelicCoefficientProduct F G (c i) α a)
    (fB : Fin 2 → ∀ p : FinitePlace F, FiniteCompletion F p ⊗[F] A → ℂ)
    (hEval : ∀ i p (g : PlaceGroupPoints F G (.inr p)),
      fB i p (finiteUnitChart F A p g).val = c i p g)
    (hEvalD : ∀ i p (g : PlaceGroupPoints F G (.inr p)),
      fB i p (Ring.inverse (finiteUnitChart F A p g).val) = c i p g⁻¹)
    (hzero : ∀ i p (u : FiniteCompletion F p ⊗[F] A), ¬IsUnit u → fB i p u = 0)
    (hzeroD : ∀ i p (u : FiniteCompletion F p ⊗[F] A), ¬IsUnit u → fB i p (Ring.inverse u) = 0)
    (W : Fin 2 → ∀ p : FinitePlace F, Set (FiniteCompletion F p ⊗[F] A))
    (φ : Fin 2 → ∀ p : FinitePlace F, SchwartzBruhat (FiniteCompletion F p ⊗[F] A))
    (R Rd : Fin 2 → FinitePlace F → RatFunc ℂ)
    (hW : ∀ i p, IsCompact (W i p) ∧ IsOpen (W i p) ∧ 1 ∈ W i p ∧ ∀ u ∈ W i p, IsUnit u)
    (hcn : ∀ i p (g : PlaceGroupPoints F G (.inr p)), finiteZetaLocalValue F A p g ∈ W i p →
      c i p g = 1 ∧ finiteReducedNormAbs F A p g = 1)
    (hφ : ∀ i p, (φ i p : FiniteCompletion F p ⊗[F] A → ℂ) = (W i p).indicator (fun _ => 1))
    (hRne : ∀ i p, R i p ≠ 0)
    (hR : ∀ i p, HasShiftedSimpleZetaValue (CompletionPadic.topologicalData p).residueCardinality
        (CompletionPadic.topologicalData p).normalizedAbs (reducedDegree F A)
        (finiteZetaAddHaar F A p) (φ i p) (fB i p) (R i p))
    (hRd : ∀ i p, HasShiftedSimpleZetaValue (CompletionPadic.topologicalData p).residueCardinality
        (CompletionPadic.topologicalData p).normalizedAbs (reducedDegree F A)
        (finiteZetaAddHaar F A p)
        (simpleFourier (finiteZetaCharacter F p) (reducedDegree F A) (finiteZetaAddHaar F A p)
          (φ i p))
        (fun u => fB i p (Ring.inverse u)) (Rd i p)) :
    ∀ᶠ s : ℝ in atTop,
      (∏ p : S, (Rd 0 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
            (1 - (s : ℂ))) /
        (R 0 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s)) =
      ∏ p : S, (Rd 1 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
            (1 - (s : ℂ))) /
        (R 1 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s) := by
  classical
  have hfin (i : Fin 2) (a : AdelicGroupPoints F G) :
      Function.HasFiniteMulSupport (fun p => c i p (atPlace F G (.inr p) a)) :=
    assembly_finite S U hev (c i) (hunit i) a
  have hb (i : Fin 2) (k : finiteFactorComplement F G (finitePlaceSelection F S)) :
      adelicCoefficientProduct F G (c i) α k.val =
        adelicCoefficientProduct F G (c 0) α k.val := by
    fin_cases i
    · rfl
    · exact (adelicCoefficientProduct_complement_eq F G S (c 0) α (c 1) (hc₁ 0) (hc₁ 1)
        hmatch k).symm
  obtain ⟨ΦR, ΦC, hTest₁, hTest, hTestpos⟩ := exists_infiniteZetaTestProduct F A α hα hα₁
  obtain ⟨a, ad, hΦs⟩ := divisionZetaTestProduct F A S hStd ΦR ΦC
  choose Φ hΦ hΦeq hΦpt using fun i : Fin 2 => hΦs (fun p : S => φ i p.val)
  have hnon (Z : ℂ → ℂ)
      (hZ : IsZetaContinuation F A (Φ 0) (coefficient F A hG (x 0 : L₂) (y 0 : L₂)) Z) :
      ∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0 :=
    divisionZetaDirectTestNonzero F A S r t U hUc hint hev hU ht (fun p : S => W 0 p.val)
      (fun p : S => φ 0 p.val) (fun p => hW 0 p.val) (fun p => hφ 0 p.val) ΦR ΦC α (c 0)
      (hunit 0) (fun p => hcn 0 p.val) hα hα₁ hTest₁ hTest hTestpos (Φ 0)
      (coefficient F A hG (x 0 : L₂) (y 0 : L₂))
      (assembly_coefficient_continuous hG (x 0 : L₂) (y 0 : L₂)) (hΦeq 0) (hF 0) Z hZ
  have hHaar : ∀ p : S, (finiteZetaAddHaar F A p.val).IsAddHaarMeasure := fun p =>
    finiteZetaAddHaar_isAddHaar F A p.val
  exact divisionZetaFactorizedComparison F A S hFE hdiv hG T₂ hT x y Φ hΦ
    (fun p : S => finiteZetaAddHaar F A p.val) (fun p : S => finiteZetaCharacter F p.val)
    (fun i p => φ i p.val) (fun i p => fB i p.val) (fun i p => R i p.val)
    (fun i p => Rd i p.val) a ad (fun k => adelicCoefficientProduct F G (c 0) α k.val)
    (fun i p => ⟨hRne i p.val, hR i p.val, hRd i p.val⟩)
    (fun i p => hzero i p.val) (fun i p => hzeroD i p.val)
    (fun i z k => assembly_point hG S (c i) α (hc₁ i) (hfin i) (x i : L₂) (y i : L₂) (hF i)
      (fun k => adelicCoefficientProduct F G (c 0) α k.val) (hb i) (fB i) (hEval i)
      (hEvalD i) (fun p => φ i p) (Φ i) a ad z k (hΦpt i z k))
    hnon

set_option maxHeartbeats 4000000 in
/-- Local tests for chosen normalized local coefficients, and the comparison of the two
global equations. -/
private theorem assembly_finish
    (hFE : DivisionGlobalZetaFunctionalEquationStatement)
    (hCusp : NonsplitAbsolutelyCuspidalZetaDataStatement)
    (hInd : IdempotentInductionZetaDataStatement)
    (r : ℕ) (hn : reducedDegree F A = r + 1) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG : IsConnectedReductive G)
    (S : Finset (FinitePlace F)) (hStd : standardGlobalAdditiveSupport F ⊆ S)
    (t : ∀ p : FinitePlace F, p ∉ S →
      (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
    (U : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hUc : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) a ∈ U p)
    (hU : ∀ p (hp : p ∉ S),
      U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp))
    (ht : ∀ p (hp : p ∉ S) (x : FiniteCompletion F p ⊗[F] A),
      t p hp x ∈ (p.adicCompletionIntegers F).matrix ↔
        ∀ j, ((Module.finBasis F A).baseChange (FiniteCompletion F p)).repr x j ∈
          p.adicCompletionIntegers F)
    (T₂ : Fin 2 → Submodule ℂ L₂) [∀ i, CompleteSpace (T₂ i)]
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i))
    (O : ∀ (i : Fin 2) (p : FinitePlace F), DivisionZetaFiniteOccurrence hG (T₂ i) (hT i) p)
    (ℓ : ∀ i p, Module.Dual ℂ (O i p).V) (w : ∀ i p, (O i p).V) (x y : ∀ i, T₂ i)
    (hℓw : ∀ i p, ℓ i p (w i p) = 1)
    (hRank : ∀ i p, IsSmoothFiniteRank (O i p).model ((ℓ i p).smulRight (w i p)))
    [Algebra.IsCentral F A] [IsSimpleRing A] [Nontrivial A]
    (hunit : ∀ i p, p ∉ S → ∀ g ∈ U p, ℓ i p ((O i p).model g (w i p)) = 1)
    (hmatch : ∀ p, p ∉ S → (fun g => ℓ 0 p ((O 0 p).model g (w 0 p))) =
      fun g => ℓ 1 p ((O 1 p).model g (w 1 p)))
    (α : InfiniteAdelicGroupPoints F G → ℂ) (hα : Continuous α) (hα₁ : α 1 = 1)
    (hF : ∀ i a, coefficient F A hG (x i : L₂) (y i : L₂) a =
      adelicCoefficientProduct F G (fun p g => ℓ i p ((O i p).model g (w i p))) α a) :
    ∃ R Rd : Fin 2 → FinitePlace F → RatFunc ℂ,
      (∀ i p, R i p ≠ 0) ∧
      (∀ i p, IsMemberZetaPair hG p (finiteZetaCharacter F p) (r + 1) (T₂ i)
        (finiteZetaAddHaar F A p) (R i p) (Rd i p)) ∧
      ∀ᶠ s : ℝ in atTop,
        (∏ p : S, (Rd 0 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
              (1 - (s : ℂ))) /
          (R 0 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s)) =
        ∏ p : S, (Rd 1 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
              (1 - (s : ℂ))) /
          (R 1 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s) := by
  choose W φ R Rd hW hcn hφ hRne hR hRd hpair using fun (i : Fin 2) (p : FinitePlace F) =>
    assembly_local_pair hCusp hInd r hn hG (T₂ i) (hT i) p (O i p).model (O i p).admissible
      (O i p).irreducible (O i p).inclusion (O i p).inclusion_ne_zero (O i p).intertwines
      (ℓ i p) (w i p) (hℓw i p) (hRank i p)
  refine ⟨R, Rd, hRne, hpair, ?_⟩
  exact assembly_core hFE hdiv hG r S hStd t U hUc hint hev hU ht T₂ hT x y
    (fun i p g => ℓ i p ((O i p).model g (w i p))) α hα hα₁
    (fun i p => assembly_coeff_one (O i p).model (ℓ i p) (w i p) (hℓw i p))
    hunit hmatch hF
    (fun i p => memberRankOneZetaCoefficient p (O i p).model (ℓ i p) (w i p))
    (fun i p g => assembly_eval p (O i p).model (ℓ i p) (w i p) g)
    (fun i p g => assembly_eval_inv p (O i p).model (ℓ i p) (w i p) g)
    (fun i p u hu => memberRankOneZetaCoefficient_nonunit p (O i p).model (ℓ i p) (w i p) hu)
    (fun i p u hu => assembly_inverse_zero p (O i p).model (ℓ i p) (w i p) u hu)
    W φ R Rd hW hcn hφ hRne hR hRd

set_option maxHeartbeats 4000000 in
/-- The finite block, the local occurrences, and factorized coefficients with a common
archimedean vector for the two summands. -/
private theorem assembly_main [Algebra.IsCentral F A] [IsSimpleRing A] [Nontrivial A]
    (hFE : DivisionGlobalZetaFunctionalEquationStatement)
    (hCusp : NonsplitAbsolutelyCuspidalZetaDataStatement)
    (hInd : IdempotentInductionZetaDataStatement)
    (r : ℕ) (hn : reducedDegree F A = r + 1) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG : IsConnectedReductive G) (Ω : Finset (FinitePlace F))
    (s : ∀ p : FinitePlace F, p ∉ Ω →
      (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
    (χ : ∀ p : FinitePlace F, p ∉ Ω →
      (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (hσ : Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤)
    (T₂ : Fin 2 → Submodule ℂ L₂)
    (hmem₂ : ∀ i, IsOutsideComponentsMember hG Ω s χ σ (T₂ i)) :
    ∃ S : Finset (FinitePlace F), Ω ⊆ S ∧
    ∃ R Rd : Fin 2 → FinitePlace F → RatFunc ℂ,
      (∀ i p, R i p ≠ 0) ∧
      (∀ i p, IsMemberZetaPair hG p (finiteZetaCharacter F p) (r + 1) (T₂ i)
        (finiteZetaAddHaar F A p) (R i p) (Rd i p)) ∧
      ∀ᶠ s : ℝ in atTop,
        (∏ p : S, (Rd 0 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
              (1 - (s : ℂ))) /
          (R 0 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s)) =
        ∏ p : S, (Rd 1 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
              (1 - (s : ℂ))) /
          (R 1 p.val).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s) := by
  classical
  have hT (i : Fin 2) : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T₂ i) :=
    (hmem₂ i).1
  have hcomplete (i : Fin 2) : CompleteSpace (T₂ i) := (hT i).1.completeSpace_coe
  obtain ⟨O⟩ : Nonempty (∀ (i : Fin 2) (p : FinitePlace F),
      DivisionZetaFiniteOccurrence hG (T₂ i) (hT i) p) :=
    ⟨fun i p => Classical.choice (nonempty_divisionZetaFiniteOccurrence hG (T₂ i) (hT i) p)⟩
  obtain ⟨S, t, U, hΩ, hStd, hUc, hint, hev, hU, ht, htail⟩ := assembly_setup r hG Ω s T₂ hT
  have hSph (p : FinitePlace F) (hp : p ∉ S) :
      Nonempty ((O 0 p).model.Equiv (O 1 p).model) ∧
      (∀ i : Fin 2, Module.finrank ℂ (fixedVectors (O i p).model (U p).toSubgroup) = 1) :=
    assembly_spherical r hG Ω s χ H σ T₂ hT hmem₂ O p (fun h => hp (hΩ h)) (t p hp) (U p)
      (hU p hp)
  obtain ⟨v, hv⟩ := assembly_unit_vector σ hσ
  choose jInf hjInf hjInfInt using fun i : Fin 2 => (hmem₂ i).2.2
  have hjRb (i : Fin 2) (g : InfiniteAdelicGroupPoints F G) (z : H) :
      jInf i (σ g z) = Rb F G hG (ofInfinite F G g) (jInf i z) :=
    assembly_intertwining hG σ (jInf i) (hjInfInt i) g z
  choose ℓ w x y hℓw hRank hHecke hcoeffProd using fun i : Fin 2 =>
    divisionZetaMemberCoefficientProduct hG (T₂ i) (hT i) (O i) U hUc S
      (fun p hp => (hSph p hp).2 i) hev (htail i) H σ hσ (jInf i) (hjInf i) (hjRb i) v
  have hunit (i : Fin 2) (p : FinitePlace F) (hp : p ∉ S) (g : PlaceGroupPoints F G (.inr p))
      (hg : g ∈ U p) : ℓ i p ((O i p).model g (w i p)) = 1 :=
    assembly_unit_level hG T₂ hT O U hUc S i (ℓ i) (w i) (hℓw i) (hHecke i) p hp g hg
  have hmatch (p : FinitePlace F) (hp : p ∉ S) :
      (fun g => ℓ 0 p ((O 0 p).model g (w 0 p))) = fun g => ℓ 1 p ((O 1 p).model g (w 1 p)) :=
    assembly_match hG T₂ hT O p (U p) (hUc p) (hSph p hp).1 (fun i => ℓ i p)
      (fun i => w i p) (fun i => hℓw i p) (fun i => hHecke i p hp)
  have hF (i : Fin 2) (a : AdelicGroupPoints F G) :
      coefficient F A hG (x i : L₂) (y i : L₂) a =
        adelicCoefficientProduct F G (fun p g => ℓ i p ((O i p).model g (w i p)))
          (fun b => inner ℂ v (σ b v)) a :=
    assembly_coefficient_product hG (x i : L₂) (y i : L₂)
      (fun p g => ℓ i p ((O i p).model g (w i p))) (fun b => inner ℂ v (σ b v))
      (hcoeffProd i) a
  have hαc := assembly_alpha_continuous hG σ (jInf 0) (hjRb 0) v
  have hα₁ := assembly_alpha_one σ v hv
  obtain ⟨R, Rd, hRne, hpair, hquot⟩ := assembly_finish hFE hCusp hInd r hn hdiv hG S hStd t U
    hUc hint hev hU ht T₂ hT O ℓ w x y hℓw hRank hunit hmatch _ hαc hα₁ hF
  exact ⟨S, hΩ, R, Rd, hRne, hpair, hquot⟩

set_option maxHeartbeats 1000000 in
/-- Package the comparison with the common standard characters and additive measures. -/
private theorem assembly_conclusion (hG : IsConnectedReductive G) (r : ℕ)
    (Ω S : Finset (FinitePlace F)) (hΩ : Ω ⊆ S) (T₀ T₁ : Submodule ℂ L₂)
    (R Rd : Fin 2 → FinitePlace F → RatFunc ℂ) (hRne : ∀ i p, R i p ≠ 0)
    (hpair₀ : ∀ p, IsMemberZetaPair hG p (finiteZetaCharacter F p) (r + 1) T₀
      (finiteZetaAddHaar F A p) (R 0 p) (Rd 0 p))
    (hpair₁ : ∀ p, IsMemberZetaPair hG p (finiteZetaCharacter F p) (r + 1) T₁
      (finiteZetaAddHaar F A p) (R 1 p) (Rd 1 p))
    (hquot : ∀ᶠ s : ℝ in atTop,
      (∏ p : S, (Rd 0 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
            (1 - (s : ℂ))) /
        (R 0 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s)) =
      ∏ p : S, (Rd 1 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality
            (1 - (s : ℂ))) /
        (R 1 p.val).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData p.val).residueCardinality s)) :
    ∃ S : Finset (FinitePlace F), Ω ⊆ S ∧
    ∃ (ψ : ∀ w : FinitePlace F, UnitaryAdditiveCharacter (FiniteCompletion F w))
      (meas : ∀ w : FinitePlace F, @Measure (FiniteCompletion F w ⊗[F] A) (placeBorel w))
      (R R' R₁ R₁' : FinitePlace F → RatFunc ℂ) (c : ℂ), c ≠ 0 ∧
      (∀ w ∈ S, IsPlaceAddHaarMeasure w (meas w)) ∧
      (∀ w ∈ S, R w ≠ 0 ∧ IsMemberZetaPair hG w (ψ w) (r + 1) T₀ (meas w) (R w) (R' w)) ∧
      (∀ w ∈ S, R₁ w ≠ 0 ∧ IsMemberZetaPair hG w (ψ w) (r + 1) T₁ (meas w) (R₁ w) (R₁' w)) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        ∏ w ∈ S, (R' w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
              (1 - (t : ℂ))) /
          (R w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
        c * ∏ w ∈ S, (R₁' w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
              (1 - (t : ℂ))) /
          (R₁ w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) := by
  refine ⟨S, hΩ, finiteZetaCharacter F, finiteZetaAddHaar F A, R 0, Rd 0, R 1, Rd 1, 1,
    one_ne_zero, fun p _ => finiteZetaAddHaar_isAddHaar F A p,
    fun p _ => ⟨hRne 0 p, hpair₀ p⟩, fun p _ => ⟨hRne 1 p, hpair₁ p⟩, ?_⟩
  filter_upwards [hquot] with u hu
  rw [one_mul, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort S]
  exact hu

set_option maxHeartbeats 2000000 in
/-- The semilocal comparison for a central division algebra, with the global equation and the
two nonsplit local statements as hypotheses. -/
private theorem semilocalZetaComparison_of_data [Algebra.IsCentral F A] [IsSimpleRing A]
    [Nontrivial A]
    (hFE : DivisionGlobalZetaFunctionalEquationStatement)
    (hCusp : NonsplitAbsolutelyCuspidalZetaDataStatement)
    (hInd : IdempotentInductionZetaDataStatement)
    (r : ℕ) (hr : Module.finrank F A = (r + 1) ^ 2) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG : IsConnectedReductive G) (Ω : Finset (FinitePlace F))
    (s : ∀ p : FinitePlace F, p ∉ Ω →
      (FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)))
    (χ : ∀ p : FinitePlace F, p ∉ Ω →
      (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (hσ : Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤)
    (T T' : Submodule ℂ L₂)
    (hmem : IsOutsideComponentsMember hG Ω s χ σ T)
    (hmem' : IsOutsideComponentsMember hG Ω s χ σ T') :
    ∃ S : Finset (FinitePlace F), Ω ⊆ S ∧
    ∃ (ψ : ∀ w : FinitePlace F, UnitaryAdditiveCharacter (FiniteCompletion F w))
      (meas : ∀ w : FinitePlace F, @Measure (FiniteCompletion F w ⊗[F] A) (placeBorel w))
      (R R' R₁ R₁' : FinitePlace F → RatFunc ℂ) (c : ℂ), c ≠ 0 ∧
      (∀ w ∈ S, IsPlaceAddHaarMeasure w (meas w)) ∧
      (∀ w ∈ S, R w ≠ 0 ∧ IsMemberZetaPair hG w (ψ w) (r + 1) T (meas w) (R w) (R' w)) ∧
      (∀ w ∈ S, R₁ w ≠ 0 ∧ IsMemberZetaPair hG w (ψ w) (r + 1) T' (meas w) (R₁ w) (R₁' w)) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        ∏ w ∈ S, (R' w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality (1 - (t : ℂ))) /
          (R w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
        c * ∏ w ∈ S, (R₁' w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality (1 - (t : ℂ))) /
          (R₁ w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) := by
  have hn : reducedDegree F A = r + 1 := by
    rw [reducedDegree, hr, pow_two, Nat.sqrt_eq]
  have hmem₂ (i : Fin 2) : IsOutsideComponentsMember hG Ω s χ σ (![T, T'] i) := by
    fin_cases i
    · exact hmem
    · exact hmem'
  obtain ⟨S, hΩ, R, Rd, hRne, hpair, hquot⟩ :=
    assembly_main hFE hCusp hInd r hn hdiv hG Ω s χ H σ hσ ![T, T'] hmem₂
  exact assembly_conclusion hG r Ω S hΩ T T' R Rd hRne (hpair 0) (hpair 1) hquot

/-- Choose matching coefficients and actual tests, and compare the two reflected global
equations. The hypotheses are the global functional equation, the nonsplit absolutely
cuspidal zeta data and the induction theorem for the local data. -/
theorem divisionOutsideComponentsSemilocalZetaComparison_of :
    DivisionZetaSemilocalAssemblyStatement := by
  intro hFE hCusp hInd E _ _ r B _ _ _ _ hr hdiv hG Ω s χ H _ _ _ σ hσ T T' hmem hmem'
  let : Nontrivial B := Module.nontrivial_of_finrank_pos (R := E) (by rw [hr]; positivity)
  let : IsSimpleRing B :=
    letI : DivisionRing B := DivisionRing.ofIsUnitOrEqZero fun a =>
      (Classical.em (a = 0)).elim Or.inr fun ha => Or.inl (hdiv a ha)
    DivisionRing.isSimpleRing B
  exact semilocalZetaComparison_of_data hFE hCusp hInd r hr hdiv hG Ω s χ H σ hσ T T' hmem hmem'

end Assembly

end Langlands.Automorphic.DivisionHeckeClass
