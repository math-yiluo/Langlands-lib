import Langlands.Endoscopy.Classification.OrderedOrbital

/-! # Mixed ordered rows from measured products of conjugacy classes -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
open MeasureTheory HarmonicAnalysis SimultaneousTransfer QuotientIntegration Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation

universe b g
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : StableSpace F}
    {L A B : LocalGroup.{g}} {O : OrderedOrbits L A B}

/-- The map of regular orbits on a single pair of quotient spaces, including
the comparison of the quotient measures and the scalar weights. -/
def ProductOrbit (V : StableSpace F) (h : rationalPoints V.J → A.X × B.X)
    (a : Tempered.OrbitTerm (Cut.measure A A.identity) A.X)
    (b : Tempered.OrbitTerm (Cut.measure B B.identity) B.X) (p : SimultaneousTransfer.Regular V.φ) (c : ℂ) : Prop :=
  letI := a.space
  letI := b.space
  SFinite a.ν ∧ SFinite b.ν ∧
    ∃ e : LeftQuotient (MulAction.stabilizer A.identity.toSubgroup a.x) ×
          LeftQuotient (MulAction.stabilizer B.identity.toSubgroup b.x) ≃ᵐ
          LeftQuotient (neutralPoints (V.S.projection p).i),
      MeasurePreserving e (a.ν.prod b.ν) (V.S.measures p).ν ∧
      a.weight * b.weight = c ∧ ∀ q,
        h (V.E.orbit V.S.action p (V.S.projection p) (e q)) =
          (ActionOrbital.orbitFunction A.identity.toSubgroup a.x id q.1,
           ActionOrbital.orbitFunction B.identity.toSubgroup b.x id q.2)

namespace ProductOrbit
variable {h : rationalPoints V.J → A.X × B.X}
    {a : Tempered.OrbitTerm (Cut.measure A A.identity) A.X}
    {b : Tempered.OrbitTerm (Cut.measure B B.identity) B.X}
    {p : SimultaneousTransfer.Regular V.φ} {c : ℂ}

theorem integral
    (H : ProductOrbit V h a b p (c * sqrtDiscriminant V.θ (V.E.project p.val)))
    {f : SchwartzBruhat A.X} {g : SchwartzBruhat B.X} {t : V.tests.Test}
    (ht : ∀ z, t.val z = f (h z).1 * g (h z).2) :
    a.weight * b.weight * Distribution.tensor a.integral b.integral (SchwartzBruhat.tensor f g) =
      c * V.S.normalized V.s p t := by
  let := a.space
  let := b.space
  obtain ⟨ha,hb,e,he,hw,horb⟩ := H
  rw [Distribution.tensor_apply_tensor, hw, Stable.normalized]
  erw [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc c]
  apply congrArg (fun z => c * sqrtDiscriminant V.θ (V.E.project p.val) * z)
  change (∫ q, ActionOrbital.orbitFunction A.identity.toSubgroup a.x f q ∂a.ν) *
    (∫ q, ActionOrbital.orbitFunction B.identity.toSubgroup b.x g q ∂b.ν) =
    ∫ q, V.E.restriction V.S.χ V.S.action p (V.S.projection p) t q ∂(V.S.measures p).ν
  rw [← integral_prod_mul, ← he.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change _ = t.val (V.E.orbit V.S.action p (V.S.projection p) (e q))
  rw [ht, horb]
  rcases q with ⟨r,s⟩
  induction r using Quotient.inductionOn with
  | h r =>
    induction s using Quotient.inductionOn with
    | h s => rfl

end ProductOrbit

/-- Read a mixed pair on any auxiliary regular point. The point need not
belong to the regular locus relative to the source. -/
def ProductRows (O : OrderedOrbits L A B) (V : StableSpace F)
    (h : rationalPoints V.J → A.X × B.X) : Prop :=
  ∀ i j : O.Regular, ∃ (p : SimultaneousTransfer.Regular V.φ) (c : ℂ)
    (r : Fin (O.pos i).count × Fin (O.neg j).count ≃ ↥(V.S.representatives p).reps),
    ∀ k, ProductOrbit V h ((O.pos i).term k.1) ((O.neg j).term k.2) (r k).val
      (c * sqrtDiscriminant V.θ (V.E.project (r k).val.val))

theorem ProductRows.mixed {h : rationalPoints V.J → A.X × B.X} (R : O.ProductRows V h)
    (i j : O.Regular) :
    ∃ (p : SimultaneousTransfer.Regular V.φ) (c : ℂ), ∀ (f : SchwartzBruhat A.X) (g : SchwartzBruhat B.X)
      (t : V.tests.Test), (∀ z, t.val z = f (h z).1 * g (h z).2) →
      Distribution.tensor (A.orbital (O.pos i)) (B.orbital (O.neg j)) (SchwartzBruhat.tensor f g) =
        c * V.tests.orbital p t := by
  obtain ⟨p,c,r,R⟩ := R i j
  refine ⟨p,c,fun f g t ht => ?_⟩
  unfold LocalGroup.orbital Tempered.OrbitRow.value
  simp only [← Distribution.tensorBilinear_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, StableSpace.tests, Stable.tests, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Finset.sum_attach (V.S.representatives p).reps]
  erw [LinearMap.sum_apply, Finset.mul_sum]
  apply Fintype.sum_equiv r
  intro k
  rw [mul_left_comm, ← mul_assoc, Distribution.tensorBilinear_apply]
  exact (R k).integral ht

namespace Classes
variable {X : SourceSpace F} {m : LocalMatching X V} (C : O.Classes m)

/-- On the diagonal the target weights use the raw matching convention. -/
def ProductTarget (h : rationalPoints V.J → A.X × B.X) : Prop :=
  ∀ δ k, ProductOrbit V h ((O.pos (C.row δ)).term k.1) ((O.neg (C.row δ)).term k.2)
    (C.target δ k).val (C.scale δ)

theorem targetTest_of_product {h : rationalPoints V.J → A.X × B.X} (R : C.ProductTarget h)
    {k : SchwartzBruhat (A.X × B.X)} {t : V.tests.Test} (ht : ∀ z, t.val z = k (h z)) :
    C.TargetTest k t := by
  intro δ j
  let := ((O.pos (C.row δ)).term j.1).space
  let := ((O.neg (C.row δ)).term j.2).space
  obtain ⟨ha,hb,e,he,hw,horb⟩ := R δ j
  refine ⟨ha,hb,e,he,fun q => ?_⟩
  let p := (C.target δ j).val
  change _ = (C.scale δ : ℂ) * t.val (V.E.orbit V.S.action p (V.S.projection p) (e q))
  rw [hw, ht, horb]

/-- Compare orbit points on the full source quotient and record the weight
of each class, separately from evaluation against a test. -/
def SourceOrbits (h : rationalPoints X.G → L.X) : Prop :=
  ∀ δ j,
    let a := (O.source (C.row δ)).term j
    let p := (C.source δ j).val
    letI := a.space
    ∃ e : LeftQuotient (MulAction.stabilizer L.identity.toSubgroup a.x) ≃ᵐ
        LeftQuotient ((rationalTwist X.α).centralizer p.val),
      MeasurePreserving e a.ν (X.D.full p).ν ∧
      a.weight = (C.scale δ : ℂ) * Transfer.rawFactor m.A δ.val p ∧
      ∀ x, ActionOrbital.orbitFunction L.identity.toSubgroup a.x id
        (e.symm (leftQuotientMap _ x)) = h ((rationalTwist X.α).conj x p.val)

theorem sourceTest_of_orbits {h : rationalPoints X.G → L.X} (R : C.SourceOrbits h)
    (hω : X.D.ω = 1) {f : SchwartzBruhat L.X} {u : SchwartzBruhat (rationalPoints X.G)}
    (hu : ∀ z, u z = f (h z)) :
    C.SourceTest f u := by
  intro δ j
  let a := (O.source (C.row δ)).term j
  let p := (C.source δ j).val
  let := a.space
  obtain ⟨e,he,hw,horb⟩ := R δ j
  refine ⟨e,he,fun q => ?_⟩
  have ev : ActionOrbital.orbitFunction L.identity.toSubgroup a.x f q =
      f (ActionOrbital.orbitFunction L.identity.toSubgroup a.x id q) := by
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hz : (rationalTwist X.α).centralizer p.val ≤
      (1 : rationalPoints X.G →* ℂˣ).ker := fun _ _ => rfl
  rw [hw, ev, hω, weightedOrbit, dite_eq_left hz]
  obtain ⟨q,rfl⟩ := e.symm.surjective q
  rw [e.apply_symm_apply]
  induction q using Quotient.inductionOn with
  | h x =>
    erw [horb x]
    change _ = _ * (1 * u ((rationalTwist X.α).conj x p.val))
    rw [one_mul, hu]

end Classes
end Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
