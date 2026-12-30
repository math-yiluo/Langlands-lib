import Langlands.Stabilization.Geometric.UnipotentRegularImages

/-! # Matching the regular sums of two original tests -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open TransferRow TransferRow.OrbitMap

variable {F : Type} [Field F] [NumberField F] {A B C D E H : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {e : E.Source} {h : H.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {P : PlaceMatching e h}

/-- Local normalizations along a map of matching orbits. -/
structure RowChange (N : PlaceMatching c d) (M : PlaceMatching a b)
    (v : Place F) (z : (N.locus v).regular) (q : (M.locus v).regular) extends
    OrbitMap N M v z q where
  k : (C v).Index → ℂ
  t : ℂ
  r : ℂˣ
  factor : ∀ p hp, t * ((N.factors v).Δ z p * k p) =
    (r : ℂ) * (M.factors v).Δ q (lift p hp)

def RowChange.refl (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular) :
    RowChange M M v q q where
  toOrbitMap := OrbitMap.refl M v q
  k _ := 1
  t := 1
  r := 1
  factor _ _ := by simp [OrbitMap.refl]

variable {X : Type} [Fintype X]

/-- A finite test matched at a fixed row, with source orbital descent
and the target orbital changes on a rational transversal. -/
structure FinitePath (N : PlaceMatching c d) (M : PlaceMatching a b) (w : FinitePlace F)
    (q : (M.locus (.inr w)).regular) (f : (A (.inr w)).Test) (x : X → ℂ) where
  z : (N.locus (.inr w)).regular
  J : RowChange N M (.inr w) z q
  u : (C (.inr w)).Test
  g : (D (.inr w)).Test
  matched : N.family.MatchesLocal (some w) u g
  source : ∀ p hp, (c.atPlace (.inr w)).orbital p u =
    J.k p * (a.atPlace (.inr w)).orbital (J.lift p hp) f
  classes : X ≃ ↥((d.atPlace (.inr w)).R z.val.1 z.val.2).reps
  target : ∀ i, x i = (J.t * ((D (.inr w)).weight z.val.1 z.val.2 : ℂ)) *
    (d.atPlace (.inr w)).toOrbitalInputs.classical ⟨z.val.1,(classes i).val⟩ g

theorem FinitePath.sum {w : FinitePlace F} {q : (M.locus (.inr w)).regular}
    {f : (A (.inr w)).Test} {x : X → ℂ} (T : FinitePath N M w q f x) :
    ∑ i, x i = (T.J.r : ℂ) * ∑ᶠ i, ambientFactor M (.inr w) q i *
      ambientOrbital M (.inr w) q f i := by
  let L := T.J.alignment T.J.k T.J.t T.J.r T.J.factor
  refine (finite_sum N w T.z T.matched T.classes x L.targetScale T.target).trans ?_
  apply L.finite T.u (ambientOrbital M (.inr w) q f)
  intro p hp
  exact (T.source p hp).trans (congrArg (T.J.k p * ·) (T.J.orbital_label p hp f).symm)

/-- The infinite test is matched jointly. Only the changes of orbital
normalizations and the changes of transfer factors split by place. -/
structure JointPath (N : PlaceMatching c d) (M : PlaceMatching a b)
    (q : InfiniteData.regular (fun w => M.locus (.inl w))) (f : A.infinite.Test)
    (x : X → ℂ) where
  z : InfiniteData.regular (fun w => N.locus (.inl w))
  J : ∀ w, RowChange N M (.inl w) (InfiniteData.localRow z w) (InfiniteData.localRow q w)
  u : C.infinite.Test
  g : D.infinite.Test
  matched : N.family.MatchesLocal none u g
  source : ∀ (p : C.infinite.Index) (hp : ∀ w, (N.locus (.inl w)).image (z.val w) (p w)),
    c.joint.orbital p u = (∏ w, (J w).k (p w)) *
      a.joint.orbital (fun w => (J w).lift (p w) (hp w)) f
  classes : X ≃ ↥(InfiniteData.representatives (fun w => d.atPlace (.inl w)) z.val)
  target : ∀ i, x i = (∏ w, (J w).t * ((D (.inl w)).weight (z.val w).1 (z.val w).2 : ℂ)) *
    d.joint.classical (fun w => ⟨(z.val w).1,(classes i).val w⟩) g

theorem JointPath.sum {q : InfiniteData.regular (fun w => M.locus (.inl w))}
    {f : A.infinite.Test} {x : X → ℂ} (T : JointPath N M q f x) :
    ∑ i, x i = ((∏ w, (T.J w).r : ℂˣ) : ℂ) *
      ∑ᶠ i, (∏ w, ambientFactor M (.inl w) (InfiniteData.localRow q w) (i w)) *
        ambientJoint M q f i := by
  let L := fun w => (T.J w).alignment (T.J w).k (T.J w).t (T.J w).r (T.J w).factor
  refine (infinite_sum N T.z T.matched T.classes x (∏ w, (L w).targetScale) T.target).trans ?_
  refine Alignment.infinite (M := N) (z := T.z)
    (d := fun w => ambientFactor M (.inl w) (InfiniteData.localRow q w))
    (c := fun w => (T.J w).r) L T.u (ambientJoint M q f) ?_
  intro p hp
  exact (T.source p hp).trans (congrArg ((∏ w, (T.J w).k (p w)) * ·)
    (joint_label (Z := T.z) (Q := q) (fun w => (T.J w).toOrbitMap) p hp f).symm)

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {V : Finset (Place F)} {δ : ζ.RegularStableClass V}

namespace Factors

/-- The two paths use the same ambient row and source test in each block. -/
structure Paths (N : PlaceMatching c d) (P : PlaceMatching e h) (M : PlaceMatching a b)
    (x y : Factors δ) where
  place : {i : V // i.val.isRight} → FinitePlace F
  atPlace : ∀ i, i.val.val = Sum.inr (place i)
  row : ∀ i, (M.locus (.inr (place i))).regular
  test : ∀ i, (A (.inr (place i))).Test
  left : ∀ i, FinitePath N M (place i) (row i) (test i) (x.finite i)
  right : ∀ i, FinitePath P M (place i) (row i) (test i) (y.finite i)
  arch : InfiniteData.regular (fun w => M.locus (.inl w))
  joint : A.infinite.Test
  infLeft : JointPath N M arch joint x.joint
  infRight : JointPath P M arch joint y.joint

private theorem ratio (u v : ℂˣ) (z : ℂ) : (u : ℂ) * z = ((u / v : ℂˣ) : ℂ) * ((v : ℂ) * z) := by
  rw [← mul_assoc,← Units.val_mul,div_mul_cancel]

theorem Paths.match_of_product {x y : Factors δ} (T : Paths N P M x y)
    (hn : (∏ i, (T.left i).J.r) * (∏ w, (T.infLeft.J w).r) =
      (∏ i, (T.right i).J.r) * (∏ w, (T.infRight.J w).r)) : x.Match y := by
  refine ⟨fun i => (T.left i).J.r / (T.right i).J.r,
    (∏ w, (T.infLeft.J w).r) / (∏ w, (T.infRight.J w).r), ?_,?_,?_⟩
  · rw [Finset.prod_div_distrib,div_mul_div_comm,hn,div_self']
  · intro i
    rw [(T.left i).sum,(T.right i).sum]
    exact ratio _ _ _
  · rw [T.infLeft.sum,T.infRight.sum]
    exact ratio _ _ _

end Factors
end Langlands.Stabilization.Geometric.RegularOrbit
