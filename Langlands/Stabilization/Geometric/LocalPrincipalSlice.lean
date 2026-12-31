import Langlands.Stabilization.Geometric.LocalCentralBasis
import Langlands.Stabilization.Geometric.LocalSourceMaps
import Langlands.Stabilization.Geometric.LocalStableSlice
import Langlands.Stabilization.Ordinary.Local.NoncentralStableGermDescent

/-! # The principal top germ on a centralizer slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
  {L : SourceLevi X M} {N : SourceLevi Y R} {t : LocalTriplet X} {v : LocalTriplet Y}
  {S : StableInputs t L} {C : StableInputs v N} {D : GermCentre M} {U : GermCentre X}
  {A : GermCentre R} {B : GermCentre Y}
  (W : StableGermSlice S C D U A B) {Q : StableGermDomain}
  {q : Dist R.tests →ₗ[ℂ] Dist Y.tests}

/-- The normalized output of stable germ descent, as a linear map in the
lower germ value. The coefficient uses the kernel of the centre projection. -/
def sliceOutput : Dist Y.tests →ₗ[ℂ] Dist X.tests :=
  if W.same then (Nat.card W.projection.ker : ℂ)⁻¹ • W.c.dualMap else 0

theorem sliceOutput_stable (δ : Dist Y.tests)
    (hδ : δ ∈ stableSourceOver Y C.ambient (B.param.fibre B.c)) :
    sliceOutput W δ ∈ stableDual X.tests (sourceRows X S.ambient) := by
  rw [sliceOutput]
  split
  · exact Submodule.smul_mem _ _ (stable_slice_dual W.output hδ)
  · exact Submodule.zero_mem _

include W in
/-- Both lower fibres are singletons. The Levi chart on points must
align their origins. -/
theorem slice_contains_iff : B.Contains N A ↔ N.L.chart.j 1 = 1 := by
  constructor
  · intro h
    have hx := h W.P.S.identity
    have hi := W.Q.S.identity
    exact (SourceHeight.central_conjugate (X := Y) W.Q.S.untwisted 1 _
      ((B.param.classes 1 _ hi.1 hx.1).mp (hi.2.trans hx.2.symm))).symm
  intro ho x hx
  have hi := W.P.S.identity
  have he : (1 : rationalPoints R.G) = x :=
    SourceHeight.central_conjugate (X := R) W.P.S.untwisted 1 x
      ((A.param.classes 1 x hi.1 hx.1).mp (hi.2.trans hx.2.symm))
  rw [← he, ho]
  exact W.Q.S.identity

variable {Z J : Type} (T : TranslatedUnipotent X Z J)
  {s : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- A strict descent with its own lower germ selection gives the principal
alternative. When the split components differ the sum is empty. -/
theorem principalTop_of_slice (patch : RegularStablePatch W.P L N)
    (ht : Tendsto R.tests.eval (sourceRegularNear N A) (A.near (equisingularSupport N)))
    (lower : W.same → N.L.chart.j 1 = 1 ∧ TripletPrior v.kind v.dimSC t.kind t.dimSC ∧
      ∃ b, Q C b A B q)
    (desc : ∀ᶠ x in W.near, s (W.r.dualMap x) = sliceOutput W (q x)) :
    T.PrincipalTop Q S D s U := by
  obtain ⟨arg,ha,he⟩ := patch.exists_lift W.input ht
  have heq : ∀ᶠ i in sourceRegularNear L D,
      s (sourceStableRow S.levi i).val = sliceOutput W (q (arg i)) := by
    filter_upwards [he, ha.eventually desc] with i hi hd
    exact (congrArg s hi.symm).trans hd
  by_cases hw : W.same
  · obtain ⟨ho,prior,b,hb⟩ := lower hw
    let a : StableSourceDescent Q S D :=
      ⟨Y,R,v,prior,N,C,b,A,B,(slice_contains_iff W).mpr ho,q,hb,arg,ha,
        fun _ => sliceOutput W, fun _ => sliceOutput_stable W⟩
    apply TranslatedUnipotent.PrincipalTop.descent U (fun _ : Unit => a)
    simpa only [Fintype.sum_unique, a] using heq
  · apply TranslatedUnipotent.PrincipalTop.descent U (fun i : Empty => nomatch i)
    simpa only [sliceOutput, ite_eq_right hw, LinearMap.zero_apply, Fintype.sum_empty] using heq

set_option maxHeartbeats 900000 in
/-- Apply the independent noncentral stable germ descent formula. Its
lower stability input follows from integral stability on prior triplets. -/
theorem principalTop_of_noncentral (descent : NoncentralStableGermDescent)
    (regular : RegularEquisingularStatement) (patch : RegularStablePatch W.P L N)
    {P : StabilityDomain}
    (ih : OnPriorTriplets (StabilityAssertion P) t.kind t.dimSC)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (lower : W.same → N.L.chart.j 1 = 1 ∧ TripletPrior v.kind v.dimSC t.kind t.dimSC ∧
      ∃ b, Q C b A B q)
    (Z' : LocalSystemB X)
    (K : ∀ k : (S.invariant Z').Λ, InvariantInputs ((S.invariant Z').levis k).upper)
    (u : ∀ k : (S.invariant Z').Λ, Dist M.tests →ₗ[ℂ] sourceGeom ((S.invariant Z').levis k).Y)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests)
    (E : EllipticGermDescent (S.invariant Z') D U W.near W.r.dualMap
      (StableGermSlice.weight S) (W.rows h q))
    (same : E.same ↔ W.same) (red : E.Reduction)
    (proper : ∀ y k, (E.W y).Proper k (K k) (u k))
    (raw : RawOrbitalExpansion (S.invariant Z') D K u U g)
    (hs : ⇑s =ᶠ[D.near (stableEquisingularSupport L S.levi)]
      ⇑(stableWeighted (fun j => (S.E.entry j).entry) g h)) :
    T.PrincipalTop Q S D s U := by
  have hq (hw : W.same) : StableGermValues C A B q := by
    obtain ⟨ho,prior,b,hb⟩ := lower hw
    exact prior_stable_germs_of_stability ih dev v prior N C b A B q
      ((slice_contains_iff W).mpr ho) hb
  have hd := (descent W Z' K u g h q E same red proper raw hq).2.2 s hs
  apply principalTop_of_slice W T patch ((regular F Y R N).2 A) lower
  filter_upwards [hd] with x hx
  refine hx.2.trans ?_
  rw [sliceOutput]
  split <;> rfl

end Langlands.Stabilization.Geometric
