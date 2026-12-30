import Langlands.Stabilization.Geometric.UnipotentRegularLifts

/-! # Regular transfer rows on common ambient orbital classes -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

/-- A row in classical orbital coordinates. The factor includes the
discriminant quotient, without the change of orbital measure under descent. -/
structure TransferRow (P : Type) where
  reps : Finset P
  factor : P → ℂ

namespace TransferRow

variable {P Q I : Type} (R : TransferRow P)

def apply (O : P → ℂ) : ℂ := ∑ p ∈ R.reps, R.factor p * O p

/-- The total coefficient over one ambient rational class. -/
def mass (π : P → I) (k : P → ℂ) (i : I) : ℂ :=
  ∑ p ∈ R.reps with π p = i, R.factor p * k p

theorem regroup (π : P → I) (k O : P → ℂ) (U : I → ℂ)
    (h : ∀ p ∈ R.reps, O p = k p * U (π p)) (s : Finset I)
    (hs : ∀ p ∈ R.reps, π p ∈ s) :
    R.apply O = ∑ i ∈ s, R.mass π k i * U i := by
  rw [apply, ← Finset.sum_fiberwise_of_maps_to hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hp
  rw [h p hr,he,mul_assoc]

/-- Two paths may have different sets of rational images. Only the sums
above each ambient class must agree after the change of normalization. -/
theorem compare (S : TransferRow Q) (π : P → I) (σ : Q → I) (k O : P → ℂ)
    (l O' : Q → ℂ) (U : I → ℂ) (a b r : ℂ)
    (h : ∀ p ∈ R.reps, O p = k p * U (π p))
    (h' : ∀ q ∈ S.reps, O' q = l q * U (σ q))
    (he : ∀ i ∈ R.reps.image π ∪ S.reps.image σ,
      a * R.mass π k i = r * (b * S.mass σ l i)) :
    a * R.apply O = r * (b * S.apply O') := by
  let s := R.reps.image π ∪ S.reps.image σ
  rw [R.regroup π k O U h s (fun _ hp => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    S.regroup σ l O' U h' s (fun _ hq => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc,he i hi,mul_assoc,mul_assoc]

def direct (P : Type) [Fintype P] : TransferRow P := ⟨Finset.univ,fun _ => 1⟩

theorem direct_apply [Fintype P] (O : P → ℂ) : (direct P).apply O = ∑ p, O p := by
  simp [direct,apply]

section Product

variable {ι : Type} [Fintype ι] {X Y : ι → Type} (T : ∀ j, TransferRow (X j))

def product : TransferRow (∀ j, X j) where
  reps := Fintype.piFinset fun j => (T j).reps
  factor p := ∏ j, (T j).factor (p j)

/-- The joint coefficient separates even when the joint test does not. -/
theorem product_mass (π : ∀ j, X j → Y j) (k : ∀ j, X j → ℂ) (i : ∀ j, Y j) :
    (product T).mass (fun p j => π j (p j)) (fun p => ∏ j, k j (p j)) i =
      ∏ j, (T j).mass (π j) (k j) (i j) := by
  simp only [mass, Finset.sum_filter]
  rw [Finset.prod_univ_sum (fun j => (T j).reps)
    (fun j p => if π j p = i j then (T j).factor p * k j p else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  simp only [product, funext_iff]

end Product

variable {F : Type} [Field F] [NumberField F] {A B : PlaceTests F}
    {a : A.Source} {b : B.Target} (M : PlaceMatching a b)

def localRow (v : Place F) (q : (M.locus v).regular) : TransferRow (A v).Index where
  reps := (M.classes v q).reps
  factor := (M.factors v).full q

def infiniteRow (q : InfiniteData.regular (fun w => M.locus (.inl w))) :
    TransferRow A.infinite.Index :=
  product fun w => localRow M (.inl w) (InfiniteData.localRow q w)

theorem finite_sum (v : FinitePlace F) (q : (M.locus (.inr v)).regular)
    {f : (A (.inr v)).Test} {g : (B (.inr v)).Test}
    (hm : M.family.MatchesLocal (some v) f g) {X : Type} [Fintype X]
    (e : X ≃ ↥((b.atPlace (.inr v)).R q.val.1 q.val.2).reps) (x : X → ℂ) (u : ℂ)
    (hx : ∀ t, x t = u * (b.atPlace (.inr v)).toOrbitalInputs.classical
      ⟨q.val.1,(e t).val⟩ g) :
    ∑ t, x t = u * (localRow M (.inr v) q).apply
      (fun p => (a.atPlace (.inr v)).classical p f) := by
  have h := (M.finiteMatch_iff v f g).mpr hm q
  change (b.atPlace (.inr v)).classical q.val g = (localRow M (.inr v) q).apply
    (fun p => (a.atPlace (.inr v)).classical p f) at h
  rw [← h, LocalTestData.StableInputs.classical, LocalTestData.Measures.stableClassical,
    LinearMap.sum_apply,Finset.mul_sum,← Finset.sum_attach ((b.atPlace (.inr v)).R q.val.1 q.val.2).reps,
    Finset.attach_eq_univ]
  exact Fintype.sum_equiv e _ _ hx

theorem infinite_sum (q : InfiniteData.regular (fun w => M.locus (.inl w)))
    {f : A.infinite.Test} {g : B.infinite.Test} (hm : M.family.MatchesLocal none f g)
    {X : Type} [Fintype X]
    (e : X ≃ ↥(InfiniteData.representatives (fun w => b.atPlace (.inl w)) q.val))
    (x : X → ℂ) (u : ℂ)
    (hx : ∀ t, x t = u * b.joint.classical (fun w => ⟨(q.val w).1,(e t).val w⟩) g) :
    ∑ t, x t = u * (infiniteRow M q).apply (fun p => a.joint.classical p f) := by
  have h := (M.jointMatch_iff f g).mpr hm q
  change InfiniteData.stableClassical (fun w => b.atPlace (.inl w)) b.joint q.val g =
    (infiniteRow M q).apply (fun p => a.joint.classical p f) at h
  rw [← h,InfiniteData.stableClassical,LinearMap.sum_apply,Finset.mul_sum,
    ← Finset.sum_attach (InfiniteData.representatives (fun w => b.atPlace (.inl w)) q.val),
    Finset.attach_eq_univ]
  exact Fintype.sum_equiv e _ _ hx

end TransferRow
end Langlands.Stabilization.Geometric.RegularOrbit
