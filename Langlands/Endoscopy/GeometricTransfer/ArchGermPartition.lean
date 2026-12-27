import Langlands.Endoscopy.GeometricTransfer.ArchContinuity
import Langlands.Endoscopy.GeometricTransfer.ChamberLifts

/-! # Continuous separation of finitely many orbital germs -/

noncomputable section
open Filter Set Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w a
variable {A : ArchOrbital.{u,v,w}}

private theorem eval_ext {x y : A.Q} (h : ∀ i, A.tests.eval i x = A.tests.eval i y) : x = y := by
  obtain ⟨f, rfl⟩ := A.proj_surjective x
  obtain ⟨g, rfl⟩ := A.proj_surjective y
  exact (A.tests.classOf_eq_iff f g).mpr h

namespace TestStages
variable (R : TestStages.{u,v,w,a} A) (hf : R.FinalTo A.Q)

include hf in
/-- An orbital multiplier which preserves the set of orbital transforms is continuous. -/
theorem diagonal (b : A.tests.Index → ℂ)
    (h : ∀ x : A.Q, ∃ y : A.Q, ∀ j, A.tests.eval j y = b j * A.tests.eval j x) :
    ∃ T : A.Q →L[ℂ] A.Q, ∀ x j, A.tests.eval j (T x) = b j * A.tests.eval j x := by
  choose t ht using h
  let L : A.Q →ₗ[ℂ] A.Q := {
    toFun := t
    map_add' := fun x y => eval_ext (A := A) fun j => by rw [ht, map_add, map_add, ht, ht, mul_add]
    map_smul' := fun c x => eval_ext (A := A) fun j => by
      simp only [ht, map_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  refine ⟨⟨L, (A.continuous_iff L).mpr (hf (L.comp A.proj.toLinearMap) ?_)⟩, ht⟩
  intro n
  refine (R.continuous_of_all (L.comp (R.quotient.map n).toLinearMap) ?_).1
  intro j
  exact ((R.orbital n j).const_mul (b j)).congr fun x => (ht (A.proj (R.map n x)) j).symm

include hf in
/-- Cut off to `U` without changing the germ along `L`. -/
theorem cutoff {S : Set A.X} {L : Filter A.tests.Index} (c : A.Cutoffs S L)
    (U : Set A.tests.Index) (hU : U ∈ L) :
    ∃ T : A.Q →L[ℂ] A.Q, (∀ x, ∀ᶠ j in L, A.tests.eval j (T x) = A.tests.eval j x) ∧
      ∀ x j, j ∉ U → A.tests.eval j (T x) = 0 := by
  obtain ⟨m, b, hm, hb, hmul⟩ := c.cut U hU
  have h : ∀ x : A.Q, ∃ y : A.Q, ∀ j, A.tests.eval j y = b j * A.tests.eval j x := by
    intro x
    obtain ⟨f, rfl⟩ := A.proj_surjective x
    obtain ⟨g, _, hg⟩ := hmul f
    exact ⟨A.proj g, hg⟩
  obtain ⟨T, ht⟩ := R.diagonal hf b h
  refine ⟨T, ?_, fun x j hj => by rw [ht, show b j = 0 by exact of_not_not (mt (@hb j) hj), zero_mul]⟩
  intro x
  obtain ⟨f, rfl⟩ := A.proj_surjective x
  obtain ⟨g, hg, he⟩ := hmul f
  have ha : g - f ∈ A.away S := by
    apply Set.disjoint_left.mpr
    intro x hx hS
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [hm x hS] with y hy
    rw [map_sub, Pi.sub_apply, hg, hy, one_mul, sub_self]
    rfl
  filter_upwards [c.avoids (g - f) ha] with j hj
  rw [map_sub, he, sub_eq_zero] at hj
  exact (ht (A.proj f) j).trans hj

end TestStages

variable {ι : Type*}

/-- On the joint support and each piece there are test cutoffs. The operators
`select i` keep the germ at `i` and vanish at all the other pieces. -/
structure GermPartition (A : ArchOrbital.{u,v,w}) (S : Set A.X) (U : ι → Set A.X) where
  L : ι → Filter A.tests.Index
  joint : A.Cutoffs S (⨆ i, L i)
  piece : ∀ i, A.Cutoffs (U i) (L i)
  select : ι → A.Q →L[ℂ] A.Q
  keep : ∀ i x, ∀ᶠ j in L i, A.tests.eval j (select i x) = A.tests.eval j x
  kill : ∀ i k, k ≠ i → ∀ x, ∀ᶠ j in L k, A.tests.eval j (select i x) = 0

variable {S : Set A.X} {U : ι → Set A.X}

def TestStages.partition (R : TestStages.{u,v,w,a} A) (hf : R.FinalTo A.Q)
    (L : ι → Filter A.tests.Index) (joint : A.Cutoffs S (⨆ i, L i))
    (piece : ∀ i, A.Cutoffs (U i) (L i))
    (sep : ∀ i, ∃ V ∈ L i, ∀ k, k ≠ i → Vᶜ ∈ L k) : A.GermPartition S U := by
  choose V hv hsep using sep
  choose T ht hzero using fun i => R.cutoff hf (piece i) (V i) (hv i)
  refine ⟨L, joint, piece, T, ht, ?_⟩
  intro i k h x
  filter_upwards [hsep i k h] with j hj
  exact hzero i x j hj

namespace GermPartition
variable (P : A.GermPartition S U)

/-- Restrict a joint germ to a single piece. -/
def restrict (i : ι) : A.Local S →L[ℂ] A.Local (U i) :=
  localMap (.id ℂ A.Q) (P.joint.maps_kernel (P.piece i) _ fun _ hx => (eventually_iSup.mp hx) i)

/-- Extend a germ by zero on all other pieces. -/
def insert (i : ι) : A.Local (U i) →L[ℂ] A.Local S :=
  localMap (P.select i) ((P.piece i).maps_kernel P.joint _ (by
    intro x hx
    apply eventually_iSup.mpr
    intro k
    by_cases h : k = i
    · subst k
      filter_upwards [P.keep i x, show ∀ᶠ j in P.L i, A.tests.eval j x = 0 from hx] with j hj hz
      exact hj.trans hz
    · exact P.kill i k h x))

@[simp] theorem restrict_insert (i : ι) (x : A.Local (U i)) : P.restrict i (P.insert i x) = x := by
  obtain ⟨y, rfl⟩ := (A.germKernel (U i)).mkQ_surjective x
  exact Cutoffs.localize_eq (P.piece i) (P.keep i y)

theorem restrict_insert_of_ne {i k : ι} (h : k ≠ i) (x : A.Local (U i)) :
    P.restrict k (P.insert i x) = 0 := by
  obtain ⟨y, rfl⟩ := (A.germKernel (U i)).mkQ_surjective x
  rw [← map_zero (A.localize (U k))]
  exact Cutoffs.localize_eq (P.piece k) (x := P.select i y) (y := 0)
    ((P.kill i k h y).mono fun _ hj => hj.trans (map_zero _).symm)

variable [Fintype ι]

theorem sum_insert (x : A.Local S) : ∑ i, P.insert i (P.restrict i x) = x := by
  obtain ⟨y, rfl⟩ := (A.germKernel S).mkQ_surjective x
  change ∑ i, A.localize S (P.select i y) = A.localize S y
  rw [← map_sum]
  apply Cutoffs.localize_eq P.joint
  apply eventually_iSup.mpr
  intro k
  have hh : ∀ᶠ j in P.L k, ∀ i, k ≠ i → A.tests.eval j (P.select i y) = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : k = i
    · exact Eventually.of_forall fun _ hi => (hi h).elim
    · exact (P.kill i k h y).mono fun _ hj _ => hj
  filter_upwards [P.keep k y, hh] with j hj hz
  rw [map_sum, Fintype.sum_eq_single k (fun i hi => hz i (Ne.symm hi)), hj]

/-- The local quotient on a finite family is the product of its local quotients. -/
def equiv : A.Local S ≃L[ℂ] (∀ i, A.Local (U i)) where
  toFun x i := P.restrict i x
  invFun f := ∑ i, P.insert i (f i)
  map_add' x y := funext fun i => map_add (P.restrict i) x y
  map_smul' c x := funext fun i => map_smul (P.restrict i) c x
  left_inv := P.sum_insert
  right_inv f := by
    funext k
    change P.restrict k (∑ i, P.insert i (f i)) = f k
    rw [map_sum, Fintype.sum_eq_single k (fun i hi => P.restrict_insert_of_ne (Ne.symm hi) (f i)),
      P.restrict_insert]
  continuous_toFun := continuous_pi fun i => (P.restrict i).continuous
  continuous_invFun := continuous_finsetSum _ fun i _ => (P.insert i).continuous.comp (continuous_apply i)

@[simp] theorem equiv_localize (x : A.Q) (i : ι) :
    P.equiv (A.localize S x) i = A.localize (U i) x := rfl

end GermPartition
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
