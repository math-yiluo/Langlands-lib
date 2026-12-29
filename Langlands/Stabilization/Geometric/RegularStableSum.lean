import Langlands.Stabilization.Geometric.RegularProjectionIntegrals
import Langlands.Stabilization.Geometric.RegularProjectionFibre

/-! Stable orbital sums on one lift of a local geometric fibre. -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w t t'
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests OrbitalLift Ordinary.RationalTest RegularOrbit StableShift LeviMeasuredPlaces
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology pointSigma pointSigma_borel orbitMeasurableSpace orbitBorelSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {P : HaarFamily W V} (hP : P.RegularImages ζ)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (i : V)
    {δ : ζ.RegularStableClass V} {p : (M.localGroup i.val).toMultipleGroup.points}
    {J : Type t} {x : J → (M.localGroup i.val).toMultipleGroup.points}

/-- The unweighted sum of actual orbital integrals in one geometric fibre. -/
def stableSum (i : V) {J : Type*} [Fintype J]
    (x : J → (M.localGroup i.val).toMultipleGroup.points)
    (m : ∀ a, QuotientMeasure (x a).2) (f : (M.localGroup i.val).toMultipleGroup.points → ℂ) : ℂ :=
  ∑ a, orbitalIntegral (x a).2 (m a).ν (fun y => f ⟨(x a).1,y⟩)

include hP hV in
theorem measures_for (hp : Occurs δ i p) (hx : Representatives W i p x) :
    ∃ m : ∀ a, QuotientMeasure (x a).2, ∀ a, P.LocalAt i (x a).1 (m a) := by
  obtain ⟨e,he⟩ := hx.index hV hp
  exact Classical.axiomOfChoice fun a => hP i (componentsOf δ i) (e a) _ (he a)

variable [Fintype J] {m : ∀ a, QuotientMeasure (x a).2}
    {f : (M.localGroup i.val).toMultipleGroup.points → ℂ}

include hV in
theorem projection_sum (hp : Occurs δ i p) (hx : Representatives W i p x)
    (hm : ∀ a, P.LocalAt i (x a).1 (m a)) (hf : HeckeFactor ζ K i f) :
    projectionIntegral hP i (componentsOf δ i) f =
      (ζ.localCharacter i.val (offset (W.localTorus i.val) p) : ℂ) * stableSum (M := M) i x m f := by
  obtain ⟨e,he⟩ := hx.index hV hp
  unfold projectionIntegral stableSum
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have hr : Rel (W.localTorus i.val) 1 p (x a) := Rel.one (hx.geometric a)
  have hs := (hr.offset_eq hp.free).trans (one_mul _)
  rw [ordinaryValue_eq hP i (componentsOf δ i) hV (e a) (he a) (hm a) hf, hs]
  rfl

include hV hP in
theorem stableSum_eq {L : Type t'} [Fintype L]
    {y : L → (M.localGroup i.val).toMultipleGroup.points} {n : ∀ b, QuotientMeasure (y b).2}
    (hp : Occurs δ i p) (hx : Representatives W i p x) (hy : Representatives W i p y)
    (hm : ∀ a, P.LocalAt i (x a).1 (m a)) (hn : ∀ b, P.LocalAt i (y b).1 (n b))
    (hf : HeckeFactor ζ K i f) : stableSum (M := M) i x m f = stableSum (M := M) i y n f := by
  exact mul_left_cancel₀ (Units.ne_zero _) ((projection_sum hP hV i hp hx hm hf).symm.trans
    (projection_sum hP hV i hp hy hn hf))

/-- Equality on the regular geometric fibres occurring in the projections. -/
def StableAgreement (P : HaarFamily W V) (ζ : W.Character) (i : V)
    (f g : (M.localGroup i.val).toMultipleGroup.points → ℂ) : Prop :=
  ∀ (δ : ζ.RegularStableClass V) (p : (M.localGroup i.val).toMultipleGroup.points),
    Occurs δ i p → ∀ (J : Type u) [Fintype J] (x : J → (M.localGroup i.val).toMultipleGroup.points),
      Representatives W i p x → ∀ m : ∀ a, QuotientMeasure (x a).2,
        (∀ a, P.LocalAt i (x a).1 (m a)) → stableSum (M := M) i x m f = stableSum (M := M) i x m g

include hV in
theorem stableAgreement_iff {g : (M.localGroup i.val).toMultipleGroup.points → ℂ}
    (hf : HeckeFactor ζ K i f) (hg : HeckeFactor ζ K i g) :
    P.StableAgreement ζ i f g ↔ ∀ r, projectionIntegral hP i r f = projectionIntegral hP i r g := by
  constructor
  · rintro h ⟨r,δ,rfl⟩
    obtain ⟨c,hc⟩ := δ.nonempty
    obtain ⟨_,j,a,_,he,_⟩ := c.property
    have ha : (⟨j,a.val⟩ : M.Points V) ∈ c.val := by rw [he]; exact W.mem_orbit _ _ _
    have hp : Occurs δ i (atPlace i ⟨j,a.val⟩) := ⟨c,hc,_,ha,rfl⟩
    obtain ⟨y,hy,_⟩ := representatives hV hp
    obtain ⟨n,hn⟩ := measures_for hP hV i hp hy
    exact (projection_sum hP hV i hp hy hn hf).trans
      ((congrArg (_ * ·) (h δ _ hp _ y hy n hn)).trans (projection_sum hP hV i hp hy hn hg).symm)
  intro h δ p hp J _ x hx m hm
  exact mul_left_cancel₀ (Units.ne_zero _) ((projection_sum hP hV i hp hx hm hf).symm.trans
    ((h (componentsOf δ i)).trans (projection_sum hP hV i hp hx hm hg)))

include hV hP in
theorem stable_kernel {D : LeviMeasuredPlaces.{u,w} ζ K} (h : D.CoversRegular)
    (a b : (D.places.tests i).Test) :
    (P.projectionTests h i).classOf a = (P.projectionTests h i).classOf b ↔
      P.StableAgreement ζ i (D.places.embed i a) (D.places.embed i b) :=
  (projectionClass_iff hP i hV h a b).trans
    (stableAgreement_iff hP hV i (D.places.heckeFactor i a) (D.places.heckeFactor i b)).symm

variable (P) {D : LeviMeasuredPlaces.{u,w} ζ K} (h : D.CoversRegular)

/-- Evaluation at a specified lift, with its central character factor restored. -/
def stableEvaluation (_hp : Occurs δ i p) : (P.projectionTests h i).Q →ₗ[ℂ] ℂ :=
  (ζ.localCharacter i.val (offset (W.localTorus i.val) p) : ℂ)⁻¹ •
    (P.projectionTests h i).eval (componentsOf δ i)

variable {P}

include hV hP in
theorem stableEvaluation_apply (hp : Occurs δ i p) (hx : Representatives W i p x)
    (hm : ∀ a, P.LocalAt i (x a).1 (m a)) (a : (D.places.tests i).Test) :
    P.stableEvaluation i h hp ((P.projectionTests h i).classOf a) =
      stableSum (M := M) i x m (D.places.embed i a) := by
  change (ζ.localCharacter i.val (offset (W.localTorus i.val) p) : ℂ)⁻¹ *
    (P.projectionTests h i).orbital (componentsOf δ i) a = _
  rw [← projectionIntegral_eq hP i (componentsOf δ i) hV h,
    projection_sum hP hV i hp hx hm (D.places.heckeFactor i a), inv_mul_cancel_left₀ (Units.ne_zero _)]

include hV in
theorem stableEvaluation_shift {ε : ζ.RegularStableClass V}
    {q : (M.localGroup i.val).toMultipleGroup.points} {z : W.LocalPoints i.val}
    (hp : Occurs δ i p) (hq : Occurs ε i q) (hz : Rel (W.localTorus i.val) z q p) :
    P.stableEvaluation i h hq =
      (ζ.localCharacter i.val z : ℂ)⁻¹ • P.stableEvaluation i h hp := by
  have hq' := (occurs_iff hV hp).mpr ⟨hq.regular, z⁻¹,hz.symm⟩
  have he : componentsOf ε i = componentsOf δ i :=
    Subtype.ext (equal_of_common_point hV hq hq')
  unfold stableEvaluation
  rw [he,hz.offset_eq hq.free,map_mul,Units.val_mul,mul_inv, mul_smul]

theorem stableEvaluation_ext {a b : (P.projectionTests h i).Q}
    (he : ∀ (δ : ζ.RegularStableClass V) (p : (M.localGroup i.val).toMultipleGroup.points)
      (hp : Occurs δ i p), P.stableEvaluation i h hp a = P.stableEvaluation i h hp b) : a = b := by
  apply regularValues_injective
  funext r
  obtain ⟨r,δ,rfl⟩ := r
  obtain ⟨c,hc⟩ := δ.nonempty
  obtain ⟨_,j,t,_,ht,_⟩ := c.property
  have hm : (⟨j,t.val⟩ : M.Points V) ∈ c.val := by rw [ht]; exact W.mem_orbit _ _ _
  have hp : Occurs δ i (atPlace i ⟨j,t.val⟩) := ⟨c,hc,_,hm,rfl⟩
  have e := he δ _ hp
  rw [stableEvaluation,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at e
  exact mul_left_cancel₀ (inv_ne_zero (Units.ne_zero _)) e

end Langlands.Stabilization.Geometric.HaarFamily
