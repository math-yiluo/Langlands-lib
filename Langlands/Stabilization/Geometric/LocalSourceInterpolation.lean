import Langlands.Stabilization.Geometric.LocalSourceHeight
import Langlands.Stabilization.Geometric.LocalStableSourceGerms
import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching

/-! # Interpolating ordinary and stable evaluations on a source Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceHeight.Evaluations

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  (E : H.Evaluations) (L : SourceLevi X M)

/-- The regular locus of the ambient group detects the row quotient. -/
def Separates : Prop :=
  ∀ x : M.tests.Q, (∀ i ∈ L.L.regular, E.row i x = 0) → ∀ i, E.row i x = 0

theorem ordinary_separates [CharZero F] (H : SourceHeight M) : H.ordinary.Separates L := by
  intro x hx
  obtain ⟨a, rfl⟩ := M.tests.kernel.mkQ_surjective x
  have ha := leviSeparation X.G M.G X.α M.α L.L M.D M.d a (fun i => hx i.val i.property)
  change ∀ i, M.tests.eval i (M.tests.classOf a) = 0
  change a ∈ M.tests.kernel at ha
  rw [← Tests.ker_classOf] at ha
  rw [LinearMap.mem_ker.mp ha]
  exact fun i => map_zero _

theorem stable_separates [CharZero F] (H : SourceHeight M) (R : StableSource M) :
    (H.stable R).Separates L := by
  intro x hx i
  exact (Submodule.mem_iInf _).mp (Equisingular.stable_detect L R x hx) i

/-- A row germ on the common regular locus determines all its singular values. -/
theorem fibre_ext (sep : E.Separates L) (c : H.Occupied) {x y : M.tests.Q}
    (h : ∀ᶠ i in sourceRegularNear L (H.centre c), E.row i x = E.row i y)
    {δ : Dist M.tests} (hd : δ ∈ E.dual) (hc : δ ∈ (H.centre c).distributions) :
    δ x = δ y := by
  classical
  erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at h
  obtain ⟨W, hw, ho, hW⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
  obtain ⟨V, hv, hm, hvw⟩ := exists_isClopen_mem_of_isOpen ho hW
  have hz : H.parameter.project hv (x - y) ∈ ⨅ i, LinearMap.ker (E.row i) := by
    rw [Submodule.mem_iInf]
    refine sep _ ?_
    intro i hi
    refine (E.cut hv (x - y) i).trans ?_
    split
    · next hV => rw [map_sub, hw (hvw hV) i rfl hi, sub_self]
    · rfl
  rw [GermCentre.distributions_eq, regularNear_singleton] at hc
  have he : δ (H.parameter.project hv (x - y)) = δ (x - y) := by
    refine geometricAt_apply_eq (A := M.tests) ⟨δ, hc⟩ ?_
    apply eventually_comap.mpr
    filter_upwards [hv.isOpen.mem_nhds hm] with a ha i hi
    have hi' : H.parameter.index i ∈ V := by
      change (H.centre c).index i ∈ V
      rw [hi]
      exact ha
    exact (H.parameter.eval_project hv _ i).trans (ite_eq_left hi')
  rw [← sub_eq_zero, ← map_sub, ← he]
  exact (Submodule.mem_dualAnnihilator _).mp hd _ hz

variable {A : Type*} [AddCommGroup A] [Module ℂ A]
  (I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A)

/-- The local interpolation property before gluing. A compact representative
works on regular rows near the class and on its full singular fibre. -/
def Germs : Prop :=
  ∀ (f : A) (c : H.Occupied), ∃ x : M.tests.Q,
    (∀ δ ∈ E.dual, δ ∈ (H.centre c).distributions → δ x = I δ f) ∧
    ∀ᶠ i in sourceRegularNear L (H.centre c), E.row i x = I (E.row i) f

/-- Adding an almost compact correction gives a compact representative on
any specified family of regular rows with a compact bound on its parameters. -/
theorem glue {J : Type*} (r : J → L.L.regular) (hg : E.Germs L I) (f : A)
    (θ : (sourceChart M).almost.Q)
    (bound : ∃ K : Set H.param.T, IsCompact K ∧
      (∀ c ∈ K, (H.param.fibre c).Nonempty) ∧ ∀ j,
      I (E.row (r j).val) f + E.eval (r j).val θ ≠ 0 → H.parameter.index (r j).val ∈ K) :
    ∃ x : M.tests.Q, ∀ j,
      E.row (r j).val x = I (E.row (r j).val) f + E.eval (r j).val θ := by
  obtain ⟨K, hk, ho, hb⟩ := bound
  refine glueEvaluations (fun j => H.parameter.index (r j).val)
    (fun j => E.row (r j).val) (fun {_} h => H.parameter.project h)
    (fun h x j _ => E.cut h x (r j).val) _ ⟨K, hk, hb⟩ ?_
  intro a
  by_cases ha : a ∈ K
  · let c : H.Occupied := ⟨a, ho a ha⟩
    obtain ⟨x, -, hx⟩ := hg f c
    have h : ∀ᶠ i in sourceRegularNear L (H.centre c),
        E.row i (x + sourceComponent M (H.height a) θ) =
          I (E.row i) f + E.eval i θ := by
      rw [sourceRegularNear, regularNear_singleton] at hx ⊢
      filter_upwards [hx, (E.eventually_component θ a).filter_mono inf_le_left] with i hi he
      rw [map_add, hi, he]
    erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at h
    obtain ⟨U, hu, hU, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
    exact ⟨U, hc, hU, _, fun j hj => hu hj (r j).val rfl (r j).property⟩
  · refine ⟨Kᶜ, ha, hk.isClosed.isOpen_compl, 0, fun j hj => ?_⟩
    rw [map_zero]
    exact (not_ne_iff.mp (mt (hb j) hj)).symm

/-- The nearly regular interpolation persists on all geometric distributions
after subtracting the correction, for any representative of the regular values. -/
theorem extend (sep : E.Separates L) (hg : E.Germs L I) (f : A)
    (u : (sourceChart M).almost.Q)
    (hu : ∀ i ∈ L.L.regular, E.eval i u = I (E.row i) f)
    {δ : Dist M.tests} (hgeom : δ ∈ sourceGeom M) (hd : δ ∈ E.dual) :
    Function.HasFiniteSupport (fun y => δ (sourceComponent M y u)) ∧
      value δ u = I δ f := by
  let l := (Module.Dual.eval ℂ A f).comp I
  refine E.value_eq u l ?_ hgeom hd
  intro c d hd hc
  obtain ⟨x, hx, hr⟩ := hg f c
  refine (E.fibre_ext L sep c ?_ hd hc).trans (hx d hd hc)
  erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at hr ⊢
  filter_upwards [hr, E.eventually_component u c.val] with i hi he hreg
  rw [he, hu i hreg, hi hreg]

variable [CharZero F] {L} {t : LocalTriplet X} (q : A →ₗ[ℂ] X.tests.Q)

/-- Paired developments give the ordinary germ hypothesis. The only germ
induction used is derived from strictly earlier integral comparisons. -/
theorem ordinary_germs {P : ComparisonDomain} {Q : GermPairDomain}
    (C : ComparisonInputs t L)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (J : Type) (_ : Fintype J)
      (m : J → GermPairTerm P Q t L (H.centre c)) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PairedGermExpansion C U m gE g ∧
      ∀ f, SourceTopTerms Q t L (H.centre c) U gE g (q f)) :
    H.ordinary.Germs L (q.dualMap.comp (weightedDefect C)) := by
  intro f c
  obtain ⟨U, J, _, m, gE, g, hp, top⟩ := data c
  have ig : PriorSourceGerms Q t := prior_germs_of_comparison ih.1 dev
  obtain ⟨e, hs, hr⟩ := exists_source_local_epsilon ih ig (ht c) hp
  exact ⟨e (q f), fun δ _ hd => hs _ δ hd, hr _ (top f)⟩

/-- Lift the compact stable germ representative through the stable kernel.
Its value at any stable distribution is independent of the lift. -/
theorem stable_germs {P : StabilityDomain} {Q : StableGermDomain}
    (S : StableInputs t L) (B : LocalSystemB X)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (unstable : ∀ f, q f ∈ stableKernel X.tests (sourceRows X S.ambient))
    (data : ∀ c, ∃ (U : GermCentre X) (J : Type) (_ : Fintype J)
      (m : J → StableGermTerm P Q S (H.centre c)) (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PrincipalExpansion S B (H.centre c) U m g ∧
      ∀ f, StableSourceTopTerms Q S (H.centre c) U g (q f)) :
    (H.stable S.levi).Germs L (q.dualMap.comp (S.integral B)) := by
  intro f c
  obtain ⟨U, J, _, m, g, hp, top⟩ := data c
  obtain ⟨e, hs, hr⟩ := hp.exists_local_epsilon ih dev (ht c)
  obtain ⟨x, hx⟩ := (stableKernel M.tests (sourceRows M S.levi)).mkQ_surjective (e (q f))
  refine ⟨x, ?_, ?_⟩
  · intro δ hd hδ
    have h := hs (q f) ⟨δ, hd⟩ hδ
    rw [← hx] at h
    exact h
  · have h := hr (q f) (unstable f) (top f)
    rw [← hx] at h
    exact h

end Langlands.Stabilization.Geometric.SourceHeight.Evaluations
