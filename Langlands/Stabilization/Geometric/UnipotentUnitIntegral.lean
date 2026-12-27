import Langlands.Stabilization.Geometric.UnipotentPlaceProjection
import Langlands.Stabilization.Geometric.HeckeInterpolation

/-! # Nonvanishing of unit orbital factors on unipotent restrictions -/

noncomputable section
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory Topology Set
open scoped Classical CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_group component_hausdorff
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {W : Finset (Place F)}

namespace PlaceProjection

/-- The values of the unit test on ordinary unipotent points. Values at
central translates are governed by the central law of the test space. -/
def UnitValues (G : GlobalKGroup F) (W : Finset (Place F)) (t : G.Points W → ℂ) : Prop :=
  ∀ i : G.Index, ∃ K : ∀ v : W, Subgroup ((G.localGroup v.val).component (G.indices W i v)).points,
    (∀ v, IsOpen (K v : Set ((G.localGroup v.val).component (G.indices W i v)).points) ∧
      IsCompact (K v : Set ((G.localGroup v.val).component (G.indices W i v)).points)) ∧
    ∀ a : Points i W, (∀ v, ((G.localGroup v.val).component (G.indices W i v)).Unipotent (a v)) →
      t ⟨G.indices W i,a⟩ = (Set.univ.pi fun v : W =>
        (K v : Set ((G.localGroup v.val).component (G.indices W i v)).points)).indicator (fun _ => 1) a

private theorem meets_local (hf : G.FiniteLocalUnipotent) (v : Place F)
    (hv : ∀ w, v ≠ Sum.inl w) (j : (G.localGroup v).Index)
    (K : Subgroup ((G.localGroup v).component j).points)
    (ho : IsOpen (K : Set ((G.localGroup v).component j).points))
    (a : ((G.localGroup v).component j).points) (ha : ((G.localGroup v).component j).Unipotent a) :
    ∃ b ∈ K, IsConj a b := by
  cases v with
  | inl w => exact (hv w rfl).elim
  | inr q =>
    obtain ⟨R,hR,h⟩ := Component.reps_in_open q _ (hf _ j) K ho
    obtain ⟨b,hb,hba⟩ := h a ha
    exact ⟨b,(hR b hb).2,hba.symm⟩

theorem UnitValues.on_orbit {t : G.Points W → ℂ} (ht : UnitValues G W t)
    (hf : G.FiniteLocalUnipotent) (hw : ∀ v : W, ∀ w, v.val ≠ Sum.inl w)
    {i : G.Index} (x : Points i W)
    (hx : ∀ v, ((G.localGroup v.val).component (G.indices W i v)).Unipotent (x v)) :
    ∃ K : Set (Points i W), IsCompact K ∧ IsOpen K ∧ (∃ b ∈ K, IsConj x b) ∧
      ∀ a, IsConj x a → t ⟨G.indices W i,a⟩ = K.indicator (fun _ => 1) a := by
  obtain ⟨K,hK,he⟩ := ht i
  refine ⟨_,isCompact_univ_pi (fun v => (hK v).2),
    isOpen_set_pi finite_univ (fun v _ => (hK v).1),?_,?_⟩
  · choose y hy hxy using fun v => meets_local hf v.val (hw v) _ (K v) (hK v).1 (x v) (hx v)
    choose g hg using fun v => isConj_iff.mp (hxy v)
    exact ⟨y,fun v _ => hy v,isConj_iff.mpr ⟨g,funext hg⟩⟩
  · intro a ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp ha
    exact he _ (fun v => (hx v).conj (g v))

variable [DecidableEq (Place F)] {S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F}
    (Y : A.Enlargement S) {i j : A.G.Index}

private theorem tensor_eq (t : Y.P.tests) {x : Height A.Z i S} {y : Height A.Z i A.V}
    (hy : IsConj y.val (part Y.P.subset x.val))
    (K : Set (Points i (S \ A.V)))
    (ht : ∀ a, IsConj (part Finset.sdiff_subset x.val) a →
      t.val ⟨A.G.indices (S \ A.V) i,a⟩ = K.indicator (fun _ => 1) a)
    (f : A.T.space) (a : Height A.Z i S) (ha : IsConj x a) :
    (Y.P.tensor f t).val ⟨A.G.indices S i,a⟩ =
      (window K).indicator ((fun b => f.val ⟨A.G.indices A.V i,b⟩) ∘ project Y.P.subset) a := by
  have h := part_mem Y.P.subset hy a ha
  have he := ht (part Finset.sdiff_subset a.val) (((part (Finset.sdiff_subset : S \ A.V ⊆ S)).comp
    (A.Z.domain S (A.G.indices S i)).subtype).map_isConj ha)
  rw [Y.P.tensor_apply]
  split
  case isFalse hp => exact (hp h).elim
  change f.val ⟨A.G.indices A.V i,⟨_,h⟩⟩ *
    t.val ⟨A.G.indices (S \ A.V) i,part Finset.sdiff_subset a.val⟩ = _
  rw [he]
  by_cases ha' : part Finset.sdiff_subset a.val ∈ K
  · rw [indicator_of_mem ha', indicator_of_mem (show a ∈ window K from ha'), mul_one,
      Function.comp_apply, project, dite_eq_left h]
  · rw [indicator_of_notMem ha', indicator_of_notMem (show a ∉ window K from ha'), mul_zero]

theorem value_tensor (hc : ConjugacyMeasureStatement.{u}) (hf : A.G.FiniteLocalUnipotent)
    {t : Y.P.tests} (ht : UnitValues A.G (S \ A.V) t.val)
    {x : Height A.Z i S} {y : Height A.Z j A.V}
    (hx : ∀ v, ((A.G.localGroup v.val).component (A.G.indices S i v)).Unipotent (x.val v))
    (hy : (⟨j,ConjClasses.mk y.val⟩ : Σ k, ConjClasses (Points k A.V)) =
      ⟨i,ConjClasses.mk (part Y.P.subset x.val)⟩)
    (m : OrbitalLift.QuotientMeasure x) [IsFiniteMeasureOnCompacts m.image]
    (n : OrbitalLift.QuotientMeasure y) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : A.T.space, GeometricTests.SmoothOnDomain A.Z A.V f.val →
      OrbitalLift.value m (Y.P.tensor f t) = ((c : ℝ) : ℂ) * OrbitalLift.value n f := by
  obtain rfl : j = i := congrArg Sigma.fst hy
  have he := ConjClasses.mk_eq_mk_iff_isConj.mp (eq_of_heq (Sigma.mk.inj hy).2)
  have hw : ∀ v : ↥(S \ A.V), ∀ w, v.val ≠ Sum.inl w := by
    intro v w e
    exact (Finset.mem_sdiff.mp v.property).2 (e.symm ▸ A.T.arch w)
  obtain ⟨K,hK,ho,hb,ha⟩ := ht.on_orbit hf hw (part Finset.sdiff_subset x.val)
    (fun v => hx ⟨v.val,Finset.sdiff_subset v.property⟩)
  obtain ⟨c,hc',h⟩ := eval_window Y.P.subset (x := x) (y := y) he K hc
    (A.Z.heightCorrection A.T.arch) (A.Z.heightCorrection Y.T.arch) hK ho hb m n
  refine ⟨c,hc',fun f hs => ?_⟩
  exact h _ (continuous_iff_continuousAt.mpr (hs.continuousAt _)) _ (tensor_eq Y t he K ha f)

end PlaceProjection

namespace UnipotentSeries

open PlaceProjection GeometricTests Descent

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ W}
    {D : DistributionBasis ζ W T} {B : Type u} (P : UnipotentSeries D B)

theorem rep_unipotent (b : B) : (G.component (P.P.rep b).i).Unipotent (P.P.rep b).x := by
  have h := ((P.P.rep b).normalize_outside (P.good _) (P.P.unip b)).1
  rw [P.identity b, inv_one, one_mul] at h
  exact h

theorem measure_image_finite (hc : ConjugacyMeasureStatement.{u}) (hd : T.ApproximatesSmooth)
    (hs : ∀ f : T.space, SmoothOnDomain Z W f.val ∧ CompactSupportMod Z W f.val)
    (b : B) : IsFiniteMeasureOnCompacts (P.P.measure b).image := by
  apply (P.P.measure b).image_finite_of_tests hc
  intro a
  obtain ⟨f,hf,he⟩ := P.exists_nonzero unipotentBounded hd hs (P.P.rep b).i a
  exact ⟨_,hf,he,(P.P.realizes b).integrable f⟩

theorem exists_value (b : B) : ∃ f : T.space, OrbitalLift.value (P.P.measure b) f ≠ 0 := by
  by_contra! h
  apply D.invariant_ne_zero (D.orbital (P.P.rep b).orbitalClass)
  ext f
  have he := h f
  rw [(P.P.realizes b).value_eq] at he
  exact (mul_eq_zero.mp he).resolve_left (Units.ne_zero _)

namespace Restriction

variable [DecidableEq (Place F)] {S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F}
    {Y : A.Enlargement S} {C : Type u} {P : UnipotentSeries A.D B}
    {Q : UnipotentSeries Y.D C} (R : Restriction Y P Q)

theorem orbital_ne_zero [Fintype B] (hc : ConjugacyMeasureStatement.{u})
    (hf : A.G.FiniteLocalUnipotent) (hd : Y.T.ApproximatesSmooth)
    (hs : ∀ f : Y.T.space, SmoothOnDomain A.Z S f.val ∧ CompactSupportMod A.Z S f.val)
    (hv : ∀ f : A.T.space, SmoothOnDomain A.Z A.V f.val)
    {t : Y.P.tests} (ht : UnitValues A.G (S \ A.V) t.val) (b : C) :
    Y.P.orbital (R.added b) t ≠ 0 := by
  have := Q.measure_image_finite hc hd hs b
  let x := (Q.P.rep b).heightPoint
  let y := (P.P.rep (R.old b)).heightPoint
  have hy : (⟨(P.P.rep (R.old b)).i,ConjClasses.mk y.val⟩ :
      Σ k, ConjClasses (Points k A.V)) =
      ⟨(Q.P.rep b).i,ConjClasses.mk (part Y.P.subset x.val)⟩ := by
    have h := R.rational b
    rw [RationalOrbit.unipotentFactorClass, P.identity, Q.identity, inv_one, inv_one, one_mul,
      one_mul] at h
    exact h
  obtain ⟨c,hn,he⟩ := value_tensor Y hc hf ht (x := x) (y := y)
    (fun v => (Q.rep_unipotent b).localize ((A.G.localization v.val).component _)) hy
    (Q.P.measure b) (P.P.measure (R.old b))
  obtain ⟨f,hf⟩ := P.exists_value (R.old b)
  intro hzero
  have h := R.tensor (fun _ => 1) t b f
  rw [unit, weighted, hzero, mul_zero, zero_mul, he f (hv f)] at h
  exact (mul_ne_zero (by exact_mod_cast hn) hf) h.symm

end Restriction
end UnipotentSeries

end Langlands.Stabilization.Geometric
