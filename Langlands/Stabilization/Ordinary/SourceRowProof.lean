import Langlands.Stabilization.Ordinary.HeightImageProof
import Langlands.Stabilization.Ordinary.HeightRowIntegrals
import Langlands.Endoscopy.Global.MatchingSum

/-! # The matching sum on the source height domain -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open Langlands.Stabilization.Ordinary.RealizedTests.LocalLabels
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.HeightRows

attribute [local instance] Component.pointTopology
attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  {T : TransferSetup R ζ} {V : Finset (Place F)} (harch : ∀ w, Sum.inl w ∈ V)

/-- Collect the infinite coordinates in a single block. -/
private def packSource (T : TransferSetup R ζ) (harch : ∀ w, Sum.inl w ∈ V) :
    SourceTuple T V ≃ (∀ i : blocks V, T.source.Points i.val) where
  toFun x i := match i with
    | ⟨none, _⟩ => fun w => x ⟨.inl w, harch w⟩
    | ⟨some p, hp⟩ => x ⟨.inr p, (some_mem_blocks V p).mp hp⟩
  invFun y v := match v with
    | ⟨.inl w, _⟩ => y ⟨none, none_mem_blocks V⟩ w
    | ⟨.inr p, hp⟩ => y ⟨some p, (some_mem_blocks V p).mpr hp⟩
  left_inv x := by funext v; rcases v with ⟨_ | p, hp⟩ <;> rfl
  right_inv y := by funext i; rcases i with ⟨_ | p, hp⟩ <;> rfl

private theorem mem_packSource (D : TransferData T) (j : Row D V) (x : SourceTuple T V) :
    x ∈ sources D V j ↔ packSource T harch x ∈ D.matrix.tuples V j := by
  rw [sources, PlaceMatching.tuples, Fintype.mem_piFinset, Fintype.mem_piFinset]
  have joint : packSource T harch x ⟨none, none_mem_blocks V⟩ ∈
      D.matrix.representatives none (j ⟨none, none_mem_blocks V⟩) ↔
      ∀ w, x ⟨.inl w, harch w⟩ ∈
        (D.classes (.inl w) (rowAt D V j ⟨.inl w, harch w⟩)).reps :=
    Fintype.mem_piFinset
  constructor
  · rintro h ⟨_ | p, hp⟩
    · exact joint.mpr fun w => h ⟨.inl w, harch w⟩
    · exact h ⟨.inr p, (some_mem_blocks V p).mp hp⟩
  · rintro h ⟨w | p, hp⟩
    · exact joint.mp (h ⟨none, none_mem_blocks V⟩) w
    · exact h ⟨some p, (some_mem_blocks V p).mpr hp⟩

private theorem coefficient_packSource (D : TransferData T) (j : Row D V) (x : SourceTuple T V) :
    D.matrix.coefficient V j (packSource T harch x) = factor D V j x := by
  unfold PlaceMatching.coefficient factor
  rw [prod_blocks, prod_places harch]
  rfl

private theorem eval_orbit {v : Place F} (A : LocalTestData v) (s : A.Index) (f : A.Test)
    (q : LeftQuotient (A.stabilizer s.1 s.2)) :
    (f s.1).val ((A.ordinary s.1).orbitFunction s.2.val id q) =
      A.restrictOrbit s.1 s.2 f q := by
  induction q using Quotient.inductionOn with | h g => rfl

private theorem conj_mem (x : SourceTuple T V) (hx : x.points.2 ∈ Z.domain V x.points.1)
    (q : SourceCosets T V x) :
    (sourceConj T V x q).2 ∈ Z.domain V (sourceConj T V x q).1 := by
  obtain ⟨g, hg⟩ := sourceConj_eq T V x q
  rw [hg]
  have h := (domain_normal Z V x.points.1).conj_mem _ hx g⁻¹
  rw [inv_inv] at h
  exact h

set_option maxHeartbeats 800000 in
private theorem orbital_tprod (a : T.source.Source)
    (hσ : ∀ v : V, SigmaFiniteQuotients (a.atPlace v.val).measures)
    (x : SourceTuple T V) (hx : x.points.2 ∈ Z.domain V x.points.1)
    (f : ∀ i : blocks V, T.source.Local i.val) :
    Integrable (fun q => extendDomain Z V (sourceRealize T V harch (PiTensorProduct.tprod ℂ f))
        (sourceConj T V x q))
      (Measure.pi fun v : V => (a.atPlace v.val).measures.quotient (x v).1 (x v).2) ∧
    a.family.orbitalAt (blocks V) (packSource T harch x) (PiTensorProduct.tprod ℂ f) =
      sourceOrbital T V a x (sourceRealize T V harch (PiTensorProduct.tprod ℂ f)) := by
  let measures := fun v : V => (a.atPlace v.val).measures.quotient (x v).1 (x v).2
  have : ∀ v, SigmaFinite (measures v) := fun v => hσ v (x v)
  let u : T.source.infinite.Index := fun w => x ⟨.inl w, harch w⟩
  let g := InfiniteData.restrictOrbit (A := T.source.infinite) u (f ⟨none, none_mem_blocks V⟩)
  let v := fun p : V.toRight => (⟨.inr p.val, Finset.mem_toRight.mp p.property⟩ : ↥V)
  let b := fun p : V.toRight => (⟨some p.val,
    (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩ : ↥(blocks V))
  let k := fun p : V.toRight => (T.source (.inr p.val)).restrictOrbit
    (x (v p)).1 (x (v p)).2 (f (b p))
  have h := integral_blocks harch (X := fun i : V =>
      LeftQuotient ((T.source i.val).stabilizer (x i).1 (x i).2)) measures g k
    (a.joint.converges u (f ⟨none, none_mem_blocks V⟩))
    (fun p => (a.atPlace (.inr p.val)).converges (x (v p)).1 (x (v p)).2 (f (b p)))
  have he : (fun q => extendDomain Z V (sourceRealize T V harch (PiTensorProduct.tprod ℂ f))
        (sourceConj T V x q)) =
      fun q => g (fun w => q ⟨.inl w, harch w⟩) * ∏ p, k p (q (v p)) := by
    funext q
    rw [extendDomain, dite_eq_left (conj_mem x hx q), sourceRealize_tprod, prod_blocks]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl ?_)
    intro p _
    exact eval_orbit (T.source (.inr p.val)) (x (v p)) (f (b p)) (q (v p))
  constructor
  · rw [he]
    exact h.1
  unfold sourceOrbital sourceClassical sourceWeight
  rw [he, h.2, a.family.orbitalAt_tprod (blocks V) (packSource T harch x) f,
    prod_blocks, prod_places harch]
  conv_rhs => rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rfl

/-- The product of normalized orbital forms equals integration of the realization on
an orbit contained in the height domain. -/
private theorem orbital_realize (a : T.source.Source)
    (hσ : ∀ v : V, SigmaFiniteQuotients (a.atPlace v.val).measures)
    (x : SourceTuple T V) (hx : x.points.2 ∈ Z.domain V x.points.1) (f : T.source.At V) :
    a.family.orbitalAt (blocks V) (packSource T harch x) f =
      sourceOrbital T V a x (sourceRealize T V harch f) := by
  let ν := Measure.pi fun v : V => (a.atPlace v.val).measures.quotient (x v).1 (x v).2
  let P : T.source.At V →ₗ[ℂ] (SourceCosets T V x → ℂ) :=
    { toFun := fun t q => extendDomain Z V (sourceRealize T V harch t) (sourceConj T V x q)
      map_add' := by
        intro t s
        funext q
        simp only [map_add, Pi.add_apply, extendDomain, dite_eq_left (conj_mem x hx q)]
      map_smul' := by
        intro c t
        funext q
        simp only [map_smul, RingHom.id_apply, Pi.smul_apply, extendDomain,
          dite_eq_left (conj_mem x hx q)] }
  have hP : ∀ t, Integrable (P t) ν := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c u =>
      rw [map_smul]
      exact (orbital_tprod harch a hσ x hx u).1.smul c
    | add t s ht hs =>
      rw [map_add]
      exact ht.add hs
  have he : a.family.orbitalAt (blocks V) (packSource T harch x) =
      sourceWeight T V x • integrateForms ν P hP := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    exact (orbital_tprod harch a hσ x hx u).2
  exact LinearMap.congr_fun he f

/-- Expand the source row on its chosen rational representatives in the height domain. -/
theorem sourceRow_eq_sum : SourceRowStatement := by
  intro F _ _ S d Z R ζ T D V harch hc hσ j hj f
  have hrow : sourceRow D V j = D.matrix.matchingSum V j := D.matrix.product_eq_sum V j
  rw [hrow]
  refine (LinearMap.sum_apply (D.matrix.tuples V j) (fun p =>
    D.matrix.coefficient V j p • D.ordinary.family.orbitalAt (blocks V) p) f).trans ?_
  symm
  refine Finset.sum_equiv (packSource T harch) (mem_packSource harch D j) ?_
  intro x hx
  have hmem : x.points.2 ∈ Z.domain V x.points.1 := by
    refine heightImage T V hc (rowTarget D V j).points.2 hj x.points fun v => ?_
    exact (D.classes v.val (rowAt D V j v)).in_image (x v) (Fintype.mem_piFinset.mp hx v)
  exact congrArg₂ (· * ·) (coefficient_packSource harch D j x).symm
    (orbital_realize harch D.ordinary hσ x hmem f).symm

end Langlands.Stabilization.Ordinary.HeightRows
