import Langlands.Correspondence.Laumon.FourierFiniteCyclesStalkIso
import Langlands.Correspondence.Laumon.FourierFiniteCyclesEquivariance
import Langlands.Correspondence.Laumon.FourierFiniteCyclesNaturality
import Langlands.Correspondence.Laumon.FourierLissityReduction
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.PointStalkVanishing
import Lean.Meta.Tactic.Delta

/-!
# Vanishing cycles of the Fourier transform at a finite target point, from its inputs

The comparison of the vanishing cycles of the transform at a finite target point with the stalk
at `(∞, s̄)` of the vanishing cycles of the kernel follows from the trait restriction
isomorphism, the natural proper exchange of vanishing cycles, the acyclicity of the kernel on the
affine source open, the perverse trait calculation, and the acyclicity for the trivial character.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Lean Meta Elab _root_.Lean.Elab.Tactic Langlands.Tactic.ExactModProofs in
/-- Compare the two presentations of the exchange predicate after unfolding the chart aliases. -/
local elab "exact_exchange " term:term : tactic => withMainContext do
  let goal ← getMainGoal
  let originalTarget ← instantiateMVars (← goal.getType)
  let proof ← elabTerm term none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then
    throwError "the exchange proof has unassigned metavariables"
  let originalSource ← instantiateMVars (← inferType proof)
  let aliases := #[``IsFiniteFourierExchangeThird, ``finiteFourierChartModelMap,
    ``finiteFourierChartMap, ``finiteFourierChartSpecialMap, ``Ab,
    ``FiniteFourierExchangeThird, ``VanishingCyclesExchangeThird,
    ``finiteFourierChartVanishingCycles, ``vanishingCycles]
  let target ← deltaExpand originalTarget aliases.contains
  let source ← deltaExpand originalSource aliases.contains
  let (body, state) ← (rebuildReducible target source #[] true).run {}
  let parameters := state.holes.map fun hole => Expr.fvar hole.fvarId
  let mut motive := body.abstract parameters
  for hole in state.holes.reverse, index in (List.range state.holes.size).reverse do
    motive := .lam (.mkSimple s!"h{index}") (hole.type.abstractRange index parameters)
      motive .default
  let auxMotive ← mkAuxDefinition (← mkAuxDeclName `_exchangeMotive) (← inferType motive) motive
    (zetaDelta := true) (compile := false)
  let source' := mkAppN auxMotive (state.holes.map (·.termProof))
  let target' := mkAppN auxMotive (state.holes.map (·.goalProof))
  let equality := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) target'
  let result := mkApp4 (mkConst ``Eq.mp [Level.zero]) source' target equality
    (mkExpectedPropHint proof source)
  goal.assign (mkExpectedPropHint result originalTarget)
  replaceMainGoal []

section Stalks

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k A : Type u} [Field k] [CommRing A] {ι : A →+* endStrictRing k}

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

/-- An isomorphism between the restrictions of two complexes to points identifies the
vanishing of their stalk cohomology. -/
theorem isZero_pointStalkCohomology_iff_of_isIso {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
    {C₁ : 𝔻(strictChartSpecial ι f₁)} {C₂ : 𝔻(strictChartSpecial ι f₂)}
    {F : Type u} [CommRing F] {x₁ : Spec (.of F) ⟶ strictChartSpecial ι f₁}
    {x₂ : Spec (.of F) ⟶ strictChartSpecial ι f₂}
    (r : L((x₂)^*⟦Λ⟧).obj C₂ ⟶ L((x₁)^*⟦Λ⟧).obj C₁) [IsIso r] (n : ℤ) :
    IsZero (pointStalkCohomology Λ f₂ C₂ x₂ n) ↔ IsZero (pointStalkCohomology Λ f₁ C₁ x₁ n) := by
  have : IsIso (pointComplexMap Λ r) := by
    dsimp only [pointComplexMap]
    infer_instance
  exact Iso.isZero_iff ((DerivedCategory.homologyFunctor _ n).mapIso (asIso (pointComplexMap Λ r)))

set_option maxHeartbeats 100000 in
/-- The stalk cohomology of a zero complex at the geometric point `Spec R^nr/(t)` vanishes. -/
private theorem isZero_pointStalkCohomology_of_isZero {κ : Type u} [Field κ] [Finite κ]
    {X : Scheme.{u}}
    {f : X ⟶ Spec (.of A)} {C : 𝔻(strictChartSpecial ι f)} (hC : IsZero C)
    (x : Spec (.of (strictResidueRing κ)) ⟶ strictChartSpecial ι f) (n : ℤ) :
    IsZero (pointStalkCohomology Λ f C x n) :=
  isZero_pointStalkCohomology Λ f C (isField_strictResidueRing (k := κ))
    (isSepClosed_strictResidueRing (k := κ)) x n (Functor.map_isZero _ hC)

end Stalks

section Assembly

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ι" => endStrictRingHom κ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "π[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)

set_option maxHeartbeats 200000 in
set_option Elab.async false in
/-- The third component of a natural proper exchange along the strict finite chart, at the strict
pullback of the chart kernel, is a third component as in `IsFiniteFourierExchangeThird`. -/
theorem isFiniteFourierExchangeThird_of_natural (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    {S : VanishingCyclesMaps ι π[a]} {T : VanishingCyclesMaps ι f₀}
    {t : ∀ K, VanishingCyclesExchangeThird ι π[a] (Category.comp_id _) Λ K}
    (ht : IsNaturalVanishingCyclesProperExchange ι π[a] (Category.comp_id _) Λ S T t)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsFiniteFourierExchangeThird ℓ ψ a K
      (t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) := by
  exact_exchange ht.1 (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))

set_option maxHeartbeats 400000 in
/-- For a natural proper exchange along the strict finite chart, invertible trait restriction
and acyclicity of the kernel on the affine source open, the third components of the exchange at
the strict pullbacks of the chart kernels satisfy the conditions of
`IsFiniteFourierStalkComparison`. -/
theorem isFiniteFourierStalkComparison_of_exchange (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    {S : VanishingCyclesMaps ι π[a]} {T : VanishingCyclesMaps ι f₀} (hT : T.IsSystem)
    {t : ∀ K, VanishingCyclesExchangeThird ι π[a] (Category.comp_id _) Λ K}
    (ht : IsNaturalVanishingCyclesProperExchange ι π[a] (Category.comp_id _) Λ S T t)
    (hR : ∀ K, IsIso (finiteFourierTraitRestrictionMap ℓ ψ κ a K))
    (hC : ∀ K, IsZero (L(((finiteFourierAffineSpecialOpen k a).ι)^*⟦Λ⟧).obj
      (finiteFourierChartVanishingCycles ℓ ψ a K)))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsFiniteFourierStalkComparison ℓ ψ a S T
      (fun K => t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) K := by
  have h₂ := isFiniteFourierExchangeThird_of_natural ℓ ψ a ht K
  have h₃ := isIso_finiteFourierStalkRestriction ℓ hT.1 ψ a K
    (t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) (hR K) h₂ (hC K)
  have h₄ := fun σ => finiteFourierStalkRestriction_equivariant ℓ hT ht ψ K σ
  delta IsFiniteFourierStalkComparison
  beta_reduce
  refine ⟨hC K, h₂, h₃, h₄, fun K' g => ?_⟩
  exact_mod_proofs_defeq 300000 (finiteFourierStalkRestriction_naturality ℓ hT ht ψ g)

set_option maxHeartbeats 400000 in
/-- Concentration in degree `−1`: an isomorphism between the two point restrictions transfers
the perverse trait calculation for nontrivial `ψ`; for trivial `ψ` the kernel vanishing cycles
are zero. -/
theorem finiteFourierStalkCohomology_concentrated [Finite κ] (ψ : AddChar k (PadicAlgCl ℓ))
    (a : κ) (T : VanishingCyclesMaps ι f₀) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (t : FiniteFourierExchangeThird ℓ ψ a K)
    (h : IsIso (finiteFourierStalkRestriction ℓ T ψ a K t))
    (hPerv : PerverseFiniteTraitVanishingDegreeStatement.{u})
    (hTriv : TrivialCharacterFiniteChartAcyclicityStatement.{u})
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    (∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology Λ π[a]
      (finiteFourierChartVanishingCycles ℓ ψ a K) (finiteFourierInfinityStrictPoint k a) n)) ∧
    ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology Λ f₀
      (finiteFourierTargetVanishingCycles ℓ ψ a K) (finiteFourierTargetPoint κ) n) := by
  have hiff := fun n => isZero_pointStalkCohomology_iff_of_isIso Λ
    (finiteFourierStalkRestriction ℓ T ψ a K t) n
  by_cases hψ : ψ = 1
  · subst hψ
    have hc : ∀ n, IsZero (pointStalkCohomology Λ π[a]
        (finiteFourierChartVanishingCycles ℓ 1 a K) (finiteFourierInfinityStrictPoint k a) n) :=
      fun n => isZero_pointStalkCohomology_of_isZero Λ (hTriv k ℓ κ a K) _ n
    exact ⟨fun n _ => hc n, fun n _ => (hiff n).2 (hc n)⟩
  · have hτ := hPerv k ℓ κ a ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)
      (isCurvePerverse_boundedConstructibleArithmeticFourier k ℓ ψ hψ K hK)
    exact ⟨fun n hn => (hiff n).1 (hτ n hn), hτ⟩

end Assembly

local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 400000 in
/-- **Vanishing cycles of the transform at a finite target point, from its inputs.** The
statement `FourierFiniteVanishingCyclesStatement` follows from the trait restriction statement,
the natural proper exchange of vanishing cycles, the acyclicity of the kernel on the affine
source open, the perverse trait calculation and the acyclicity for the trivial character. -/
theorem fourierFiniteVanishingCyclesReduction :
    FourierFiniteVanishingCyclesReductionStatement.{u} := by
  intro hTR hNat hAcyc hPerv hTriv k _ _ ℓ _ _ ψ κ _ _ _ a
  have : IsProper (finiteFourierChartMap k a) := isProper_finiteFourierChartMap k a
  obtain ⟨S, T, hS, hT, hST⟩ := hNat κ (endRing κ) (endStrictRingHom κ) _ _
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (𝟙 (Spec (.of (endRing κ))))
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (Category.comp_id _)
  obtain ⟨t, ht⟩ := hST Λ[ℓ]
  have hR : ∀ K, IsIso (finiteFourierTraitRestrictionMap ℓ ψ κ a K) := fun K =>
    (((hTR k ℓ ψ).1 κ a).2.2.2 K).1
  have hcomp := isFiniteFourierStalkComparison_of_exchange ℓ ψ a hT ht hR (hAcyc k ℓ ψ κ a)
  exact ⟨fun K hK => finiteFourierStalkCohomology_concentrated ℓ ψ a T K _ (hcomp K).2.2.1
      hPerv hTriv hK, S, T, hS, hT,
    fun K => t (strictChartPullback Λ[ℓ] (endStrictRingHom κ)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
      (finiteFourierChartKernel ℓ ψ a K)), hcomp⟩

end Langlands.Henniart.Laumon
