import Langlands.Stabilization.Geometric.LocalAuxiliaryGerms
import Langlands.Stabilization.Local.Weighted.GermConsequencesProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof
import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation

/-! # Cancellation for individual auxiliary transfer differences -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain}
  {Y V : StableSpace F}

/-- The invariant integral on the transferred argument minus the individual
endoscopic integral, with the centre index in `AmbientTransfers.individual`. -/
def individualDifference (C : ComparisonInputs t L) (i : C.E.Idx) :
    Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist X.tests :=
  C.invariant.integral.comp (C.E.levi i).transfer.dualMap -
    (C.E.ambient i).individual (C.stable i)

/-- Restricting the source defect to a single transfer gives the negative
of the individual difference. This needs descent of the sum, without any
comparison hypothesis. -/
theorem individualDifference_eq (C : ComparisonInputs t L) (i : C.E.Idx)
    {δ : Dist (C.E.levi i).Y.tests} (hδ : δ ∈ stableGeom (C.E.levi i).Y) :
    individualDifference C i δ = -weightedDefect C ((C.E.levi i).transfer.dualMap δ) := by
  classical
  let d : C.E.inputs := Pi.single i (⟨δ, hδ⟩ : stableGeom (C.E.levi i).Y)
  let E := fun j => (C.E.levi j).entry
  let U := fun j => stableGeom (C.E.levi j).Y
  have ht : C.E.transfer d = (C.E.levi i).transfer.dualMap δ :=
    weightedFamilySum_single E U (fun j => (C.E.levi j).transfer.dualMap) i ⟨δ, hδ⟩
  have hw : C.E.integral C.stable (C.E.transfer d) = (C.E.ambient i).individual (C.stable i) δ :=
    (endoscopicIntegral_transfer E U (fun j => (C.E.ambient j).individual (C.stable j))
      C.descends d).trans
        (weightedFamilySum_single E U (fun j => (C.E.ambient j).individual (C.stable j)) i ⟨δ, hδ⟩)
  rw [ht] at hw
  rw [individualDifference, weightedDefect, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, neg_sub, hw]

theorem individualDifference_zero (C : ComparisonInputs t L) (i : C.E.Idx)
    (hc : EndoscopicWeightedIdentity C)
    {δ : Dist (C.E.levi i).Y.tests} (hδ : δ ∈ stableGeom (C.E.levi i).Y) :
    individualDifference C i δ = 0 := by
  classical
  have hd : (C.E.levi i).transfer.dualMap δ ∈ sourceGeom M := by
    let d : C.E.inputs := Pi.single i (⟨δ, hδ⟩ : stableGeom (C.E.levi i).Y)
    have ht : C.E.transfer d = (C.E.levi i).transfer.dualMap δ :=
      weightedFamilySum_single (fun j => (C.E.levi j).entry)
        (fun j => stableGeom (C.E.levi j).Y) (fun j => (C.E.levi j).transfer.dualMap) i ⟨δ, hδ⟩
    exact C.E.image.le ⟨d, ht⟩
  have he := (((sourceStabilityLaws M X).2.2 _ _).1 _).mp hc _ hd
  rw [individualDifference_eq C i hδ, weightedDefect, LinearMap.sub_apply, he, sub_self, neg_zero]

/-- A term in (3.6) at a strictly larger Levi, with the incoming germ supported
on a stable semisimple fibre of its auxiliary datum. -/
structure IndividualGermTerm (P : ComparisonDomain) (t : LocalTriplet X)
    (L : SourceLevi X M) (Y : StableSpace F) where
  N : SourceSpace F
  upper : SourceLevi X N
  larger : range L.L.chart.j ⊂ range upper.L.chart.j
  C : ComparisonInputs t upper
  selected : P C
  i : C.E.Idx
  fibres : StableFibres (C.E.levi i).Y
  c : fibres.T
  h : Dist Y.tests →ₗ[ℂ] Dist (C.E.levi i).Y.tests
  support : LinearMap.range h ≤ fibres.over c
  weight : ℂ

variable {K : Type} [Fintype K]

/-- Finite sum of the properly intermediate individual terms. -/
def individualMiddle (a : K → IndividualGermTerm P t L Y) :
    Dist Y.tests →ₗ[ℂ] Dist X.tests :=
  ∑ k, (a k).weight • ((individualDifference (a k).C (a k).i).comp (a k).h)

theorem individualMiddle_eq_zero (a : K → IndividualGermTerm P t L Y)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) :
    individualMiddle a = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have hc := ih.2 (a k).upper (a k).larger (a k).C (a k).selected
  have he : (individualDifference (a k).C (a k).i).comp (a k).h = 0 := by
    apply LinearMap.ext
    intro δ
    exact individualDifference_zero (a k).C (a k).i hc ((a k).support ⟨δ, rfl⟩).1
  rw [he, smul_zero]

variable {C : ComparisonInputs t L} {i : C.E.Idx} {A : TargetLevi V (C.E.levi i).Y}
  {D : AuxiliaryCentre (C.E.levi i).Y}
  {a : K → IndividualGermTerm P t L (C.E.levi i).Y}
  {J : Type} [Fintype J] {b : J → Dist X.tests} {h : (C.E.levi i).Y.tests.Index → J → ℂ}

/-- Control of the support of transferred regular rows suffices to transfer
the entire singular fibre into the corresponding source fibre. -/
theorem transfer_mem_source_fibre (A : TargetLevi V (C.E.levi i).Y)
    (D : AuxiliaryCentre (C.E.levi i).Y) (U : GermCentre M)
    (ht : Tendsto (fun r => (C.E.levi i).transfer.dualMap ((C.E.levi i).Y.tests.eval r))
      (D.common A) (nearClasses M.tests U.index {U.c}))
    {δ : Dist (C.E.levi i).Y.tests} (hδ : δ ∈ D.distributions) :
    (C.E.levi i).transfer.dualMap δ ∈ U.distributions := by
  rw [U.distributions_eq, geometricAt, Submodule.mem_dualAnnihilator]
  intro u hu
  have hn : ∀ᶠ τ in nearClasses M.tests U.index {U.c}, τ u = 0 := by
    filter_upwards [(shalikaProjection_represents M.tests U.index {U.c}).2 u] with τ hτ
    have hm := U.ordinary_mem τ
    rw [U.distributions_eq, geometricAt, Submodule.mem_dualAnnihilator] at hm
    exact hτ.symm.trans (hm _ hu)
  have hv : (C.E.levi i).transfer u ∈ vanishing (C.E.levi i).Y.tests (D.common A) :=
    ht.eventually hn
  exact (Submodule.mem_dualAnnihilator δ).mp ((D.distributions_common A).le hδ) _ hv

/-- The negative transfer of any singular representative of the source defect
is a representative of the individual difference. -/
theorem individualDifference_transfer (A : TargetLevi V (C.E.levi i).Y)
    (D : AuxiliaryCentre (C.E.levi i).Y) (U : GermCentre M)
    (ht : Tendsto (fun r => (C.E.levi i).transfer.dualMap ((C.E.levi i).Y.tests.eval r))
      (D.common A) (nearClasses M.tests U.index {U.c}))
    (f : X.tests.Q) (u : M.tests.Q) (hu : ∀ τ ∈ U.distributions, τ u = weightedDefect C τ f)
    {δ : Dist (C.E.levi i).Y.tests} (hδ : δ ∈ D.distributions) :
    δ (-(C.E.levi i).transfer u) = individualDifference C i δ f := by
  have hm := transfer_mem_source_fibre (C := C) (i := i) A D U ht hδ
  rw [map_neg, individualDifference_eq C i hδ.1, LinearMap.neg_apply]
  exact congrArg Neg.neg (hu _ hm)

/-- The expansion with no principal upper term. `J` indexes the extended
ambient distributions and need not give independent distributions on `X`. -/
def IndividualExpansion (C : ComparisonInputs t L) (i : C.E.Idx)
    (A : TargetLevi V (C.E.levi i).Y) (D : AuxiliaryCentre (C.E.levi i).Y)
    (a : K → IndividualGermTerm P t L (C.E.levi i).Y)
    (b : J → Dist X.tests) (h : (C.E.levi i).Y.tests.Index → J → ℂ) : Prop :=
  ∀ f : X.tests.Q, ∀ᶠ r in D.common A,
    let δ := (C.E.levi i).Y.tests.eval r
    individualDifference C i δ f =
      (∑ j, h r j * b j f) + individualMiddle a δ f + individualDifference C i (D.projection δ) f

/-- Nonprincipal alternatives for (3.5). Descent gives zero coefficients in
the noncentral case. At a central class only the elliptic coefficients vanish,
and the test kills the parabolic rows. -/
inductive IndividualTopTerms (A : TargetLevi V Y) (D : AuxiliaryCentre Y)
    (b : J → Dist X.tests) (h : Y.tests.Index → J → ℂ) (f : X.tests.Q) : Prop where
  | descent (zero : ∀ j, ∀ᶠ r in D.common A, h r j = 0)
  | central (ell : Set J) (zero : ∀ j ∈ ell, ∀ᶠ r in D.common A, h r j = 0)
      (parabolic : ∀ j ∉ ell, b j f = 0)

theorem IndividualExpansion.regular (e : IndividualExpansion C i A D a b h)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {f : X.tests.Q} (top : IndividualTopTerms A D b h f) :
    ∀ᶠ r in D.common A, individualDifference C i ((C.E.levi i).Y.tests.eval r) f =
      individualDifference C i (D.projection ((C.E.levi i).Y.tests.eval r)) f := by
  have hz (j : J) : ∀ᶠ r in D.common A, h r j * b j f = 0 := by
    cases top with
    | descent he => exact (he j).mono fun r hr => by rw [hr, zero_mul]
    | central ell he hp =>
      by_cases hj : j ∈ ell
      · exact (he j hj).mono fun r hr => by rw [hr, zero_mul]
      · exact Eventually.of_forall fun _ => by rw [hp j hj, mul_zero]
  filter_upwards [e f, eventually_all.mpr hz] with r hr hzero
  simpa only [individualMiddle_eq_zero a ih, LinearMap.zero_apply,
    Finset.sum_eq_zero (fun j _ => hzero j), zero_add] using hr

theorem IndividualExpansion.exists_local_epsilon (e : IndividualExpansion C i A D a b h)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) :
    ∃ u : X.tests.Q →ₗ[ℂ] (C.E.levi i).Y.tests.Q,
      (∀ f, ∀ δ ∈ D.distributions, δ (u f) = individualDifference C i δ f) ∧
      ∀ f, IndividualTopTerms A D b h f → ∀ᶠ r in D.common A,
        (C.E.levi i).Y.tests.eval r (u f) = individualDifference C i ((C.E.levi i).Y.tests.eval r) f := by
  obtain ⟨u, hu, hr⟩ := D.exists_interpolant A (individualDifference C i)
  refine ⟨u, hu, fun f top => ?_⟩
  filter_upwards [hr f, e.regular ih top] with r hr he
  exact hr.trans he.symm

theorem IndividualExpansion.singular (e : IndividualExpansion C i A D a b h)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {f : X.tests.Q} (top : IndividualTopTerms A D b h f) {u : (C.E.levi i).Y.tests.Q}
    (hu : ∀ᶠ r in D.common A, (C.E.levi i).Y.tests.eval r u =
      individualDifference C i ((C.E.levi i).Y.tests.eval r) f) :
    ∀ δ ∈ D.distributions, δ u = individualDifference C i δ f := by
  apply (D.singular_iff A (individualDifference C i) f u).mpr
  filter_upwards [hu, e.regular ih top] with r hr he
  exact hr.trans he

#check IndividualExpansion

end Langlands.Stabilization.Geometric
