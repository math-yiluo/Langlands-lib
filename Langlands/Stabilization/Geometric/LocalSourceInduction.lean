import Langlands.Stabilization.Geometric.LocalInducedComparison
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction

/-! # Stable constant terms on the source and induction of regular rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private StableLocalization.sum_row StableLocalization.same_sum from
  Langlands.Stabilization.Local.Weighted.StableLocalizationProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  (L : SourceLevi X M) (laws : DescentLaws.{0}) (S : StableSource X) (T : StableSource M)

/-- Regular induction in the source stable quotient. The representatives
chosen in the two groups need not be related by the Levi inclusion. -/
theorem stable_induction (p : L.L.regular) :
    (L.constant laws).dualMap (stableRow M.tests (sourceRows M T) p.val) =
      stableRow X.tests (sourceRows X S) (L.L.ambient p) := by
  classical
  let a := L.L.ambient p
  obtain ⟨m⟩ := a.property
  have hX := S.quasiSplit.isConnectedReductive
  obtain ⟨U, e, he⟩ := L.L.stable_transversal p
    (fun _ h => StableRepresentatives.regular_of_geometric hX m
      (StableRepresentatives.full_torus hX S.inner m) h) (T.classes p.val)
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  erw [LinearMap.dualMap_apply, StableLocalization.sum_row, StableLocalization.sum_row,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Eq.trans ?_ (StableLocalization.same_sum S a U f).symm
  erw [← Finset.sum_attach, ← Finset.sum_attach U.reps]
  refine Fintype.sum_equiv e _ _ ?_
  intro r
  have hr : r.val ∈ L.L.regular :=
    ((L.L.corresponds_regular p).image _ ⟨r.val.property,
      (T.classes p.val).stable r.val r.property⟩).1
  have ha : L.L.ambient ⟨r.val, hr⟩ = (e r).val := Subtype.ext (he r)
  exact (L.eval laws ⟨r.val, hr⟩ (X.tests.classOf f)).trans
    (congrArg (fun i => X.tests.eval i (X.tests.classOf f)) ha)

theorem constant_mem_stableKernel (f : X.tests.Q) (hf : f ∈ stableKernel X.tests (sourceRows X S)) :
    L.constant laws f ∈ stableKernel M.tests (sourceRows M T) := by
  refine Equisingular.stable_detect L T _ fun p hp => ?_
  exact (LinearMap.congr_fun (stable_induction L laws S T ⟨p, hp⟩) f).trans
    ((Submodule.mem_iInf _).mp hf _)

/-- The normalized constant term descends to compact stable orbital classes. -/
def sourceStableConstant : sourceStableTests S →ₗ[ℂ] sourceStableTests T :=
  (stableKernel X.tests (sourceRows X S)).mapQ (stableKernel M.tests (sourceRows M T))
    (L.constant laws) (fun f hf => constant_mem_stableKernel L laws S T f hf)

theorem sourceStableConstant_eval (p : L.L.regular) (f : sourceStableTests S) :
    sourceStableValue T (sourceStableRow T p.val) (sourceStableConstant L laws S T f) =
      sourceStableValue S (sourceStableRow S (L.L.ambient p)) f := by
  obtain ⟨x, rfl⟩ := (stableKernel X.tests (sourceRows X S)).mkQ_surjective f
  exact LinearMap.congr_fun (stable_induction L laws S T p) x

theorem induce_mem_stableDual (δ : Dist M.tests)
    (hd : δ ∈ stableDual M.tests (sourceRows M T)) :
    (L.constant laws).dualMap δ ∈ stableDual X.tests (sourceRows X S) :=
  (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
    (Submodule.mem_dualAnnihilator _).mp hd _ (constant_mem_stableKernel L laws S T x hx)

namespace InducedDiagram

variable {t : LocalTriplet X} {L : SourceLevi X M} {Q : StabilityDomain}
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {J : Type} [Fintype J] (D : InducedDiagram t L R A J)
  {W : Type} [Group W] (ZG ZM : Subgroup W) (ZL : J → Subgroup W)

/-- Descent on the unstable space using the measured constant terms and
earlier stability. Preservation of the stable kernel follows from induction. -/
theorem principal_vanishes (S : StableInputs t L) (B : LocalSystemB X)
    (ih : LocalInductionHypotheses (StabilityAssertion Q) t L)
    (s : ∀ j, StableInputs (D.s j) (D.lower j)) (b : ∀ j, LocalSystemB (D.Y j))
    (sel : ∀ j, D.e ZG ZM ZL j ≠ 0 → Q (s j))
    (τ : Dist R.tests) (hτ : ∀ j, D.e ZG ZM ZL j ≠ 0 → τ ∈ stableSourceGeom R (s j).levi)
    (desc : S.integral B ((D.inner.constant laws).dualMap τ) =
      ∑ j, (D.e ZG ZM ZL j : ℂ) • ((D.upper j).constant laws).dualMap ((s j).integral (b j) τ))
    (f : X.tests.Q) (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) :
    S.integral B ((D.inner.constant laws).dualMap τ) f = 0 := by
  refine D.induced_principal laws ZG ZM ZL S B ih s b sel ?_ τ hτ desc f hf
  intro j _ p _
  exact induce_mem_stableDual (D.upper j) laws S.ambient (s j).ambient _
    (sourceStableRow (s j).ambient p).property

end InducedDiagram
end Langlands.Stabilization.Geometric
