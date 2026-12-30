import Langlands.Stabilization.Geometric.UnipotentComponentTests

/-! # Comparison of transfer products on common matching points -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open TransferRow TransferRow.OrbitMap

variable {F : Type} [Field F] [NumberField F] {A B C D E H : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {e : E.Source} {h : H.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {P : PlaceMatching e h}
    {v : Place F} {z : (N.locus v).regular} {q : (M.locus v).regular}
    {u : (P.locus v).regular}

namespace RowChange

def weight (J : RowChange N M v z q) (p : (C v).Index) : ℂ :=
  J.t * ((N.factors v).Δ z p * J.k p)

/-- Matching on the two sides with conjugate images in the ambient group. -/
structure Pair (J : RowChange N M v z q) (K : RowChange P M v u q) where
  left : (C v).Index
  right : (E v).Index
  hl : (N.locus v).image z.val left
  hr : (P.locus v).image u.val right
  same : LocalTestData.Conjugate (J.lift left hl) (K.lift right hr)

variable {J : RowChange N M v z q} {K : RowChange P M v u q}

def Pair.ambient (p : J.Pair K) : ℂ := (M.factors v).Δ q (J.lift p.left p.hl)

theorem Pair.ne_zero (p : J.Pair K) : p.ambient ≠ 0 :=
  ((M.factors v).support q _).mpr (J.image _ p.hl)

theorem Pair.left_weight (p : J.Pair K) :
    J.weight p.left = (J.r : ℂ) * p.ambient := J.factor _ p.hl

theorem Pair.right_weight (p : J.Pair K) :
    K.weight p.right = (K.r : ℂ) * p.ambient := by
  rw [ambient,(M.factors v).invariant q _ _ p.same]
  exact K.factor _ p.hr

theorem zero_of_no_pair (he : ¬ Nonempty (J.Pair K)) (i : Option ↥(M.classes v q).reps) :
    ambientFactor M v q i = 0 := by
  cases i with
  | none => rfl
  | some x =>
    have hx := (M.classes v q).in_image x.val x.property
    obtain ⟨p,hp,ep⟩ := J.covers _ hx
    obtain ⟨s,hs,es⟩ := K.covers _ hx
    exact (he ⟨⟨p,s,hp,hs,ep.trans es.symm⟩⟩).elim

end RowChange

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {V : Finset (Place F)} {δ : ζ.RegularStableClass V}

namespace Factors

/-- At a vanishing block its unit can absorb the full normalization discrepancy. -/
theorem match_of_nonvanishing {l m : Factors δ}
    (r : {i : V // i.val.isRight} → ℂˣ) (s : ℂˣ)
    (hf : ∀ i, ∑ x, l.finite i x = (r i : ℂ) * ∑ x, m.finite i x)
    (ha : ∑ y, l.joint y = (s : ℂ) * ∑ y, m.joint y)
    (hn : (∀ i, ∑ x, m.finite i x ≠ 0) → ∑ y, m.joint y ≠ 0 → (∏ i, r i) * s = 1) :
    l.Match m := by
  by_cases hi : ∑ y, m.joint y = 0
  · exact ⟨r,(∏ i, r i)⁻¹,mul_inv_cancel _,hf,by rw [ha,hi,mul_zero,mul_zero]⟩
  by_cases hfin : ∀ i, ∑ x, m.finite i x ≠ 0
  · exact ⟨r,s,hn hfin hi,hf,ha⟩
  push Not at hfin
  obtain ⟨i,hi⟩ := hfin
  let t := ((∏ j, r j) * s)⁻¹
  refine ⟨fun j => (if j = i then t else 1) * r j,s,?_,?_,ha⟩
  · rw [Finset.prod_mul_distrib,mul_assoc]
    simpa only [Finset.prod_ite_eq',Finset.mem_univ,ite_true] using
      (inv_mul_cancel ((∏ j, r j) * s))
  · intro j
    rw [hf]
    by_cases hj : j = i
    · rw [hj,hi,mul_zero,mul_zero]
    · simp [hj]

namespace ComponentPaths

variable {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V} {x y : G.Points V}
    {l m : Factors δ} (R : ComponentPaths hV N P M x y l m)

/-- Compare the actual transfer factors with the orbital changes included.
No product identity is required if any matching locus is empty. -/
def ProductLaw : Prop :=
  ∀ (p : ∀ i, (R.left i).J.Pair (R.right i).J)
    (s : ∀ w, (R.infLeft.J w).Pair (R.infRight.J w)),
    (∏ i, (R.left i).J.weight (p i).left) * (∏ w, (R.infLeft.J w).weight (s w).left) =
    (∏ i, (R.right i).J.weight (p i).right) * (∏ w, (R.infRight.J w).weight (s w).right)

theorem normal_of_pair (hn : R.ProductLaw)
    (p : ∀ i, (R.left i).J.Pair (R.right i).J)
    (s : ∀ w, (R.infLeft.J w).Pair (R.infRight.J w)) :
    (∏ i, (R.left i).J.r) * (∏ w, (R.infLeft.J w).r) =
    (∏ i, (R.right i).J.r) * (∏ w, (R.infRight.J w).r) := by
  have he := hn p s
  simp only [RowChange.Pair.left_weight,RowChange.Pair.right_weight,Finset.prod_mul_distrib] at he
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ i, ((R.right i).J.r : ℂ))] at he
  have h₁ : (∏ i, (p i).ambient) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (p i).ne_zero
  have h₂ : (∏ w, (s w).ambient) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => (s w).ne_zero
  apply Units.ext
  simp only [Units.val_mul,Units.coe_prod]
  exact mul_right_cancel₀ (mul_ne_zero h₁ h₂) he

open GeometricTests
attribute [local instance] Component.pointTopology partTopology
variable {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {f g : L.fullSpace}

theorem match_of_law {J : L.JointTest f} {J' : L.JointTest g} {U : L.FactorChoice δ}
    (R : ComponentPaths hV N P M x y (J.integrals U) (J'.integrals U))
    (hl : J.SupportedOn hV x) (hr : J'.SupportedOn hV y)
    (hn : R.ProductLaw) : (J.integrals U).Match (J'.integrals U) := by
  have ratio (α β : ℂˣ) (t : ℂ) : (α : ℂ) * t = ((α / β : ℂˣ) : ℂ) * ((β : ℂ) * t) := by
    rw [← mul_assoc,← Units.val_mul,div_mul_cancel]
  refine match_of_nonvanishing (fun i => (R.left i).J.r / (R.right i).J.r)
    ((∏ w, (R.infLeft.J w).r) / (∏ w, (R.infRight.J w).r)) ?_ ?_ ?_
  · intro i
    rw [(R.left i).sum,(R.right i).sum]
    exact ratio _ _ _
  · rw [J.sum_selected hV U hl,J'.sum_selected hV U hr,R.infLeft.sum,R.infRight.sum]
    exact ratio _ _ _
  intro hf ha
  have hp (i) : Nonempty ((R.left i).J.Pair (R.right i).J) := by
    by_contra he
    apply hf i
    rw [(R.right i).sum]
    refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun j => ?_)
    rw [RowChange.zero_of_no_pair he j,zero_mul]
  have hs (w) : Nonempty ((R.infLeft.J w).Pair (R.infRight.J w)) := by
    by_contra he
    apply ha
    rw [J'.sum_selected hV U hr,R.infRight.sum]
    refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun j => ?_)
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ w)
      (RowChange.zero_of_no_pair he (j w))) _
  rw [Finset.prod_div_distrib,div_mul_div_comm,
    R.normal_of_pair hn (fun i => (hp i).some) (fun w => (hs w).some),div_self']

end ComponentPaths
end Factors
end Langlands.Stabilization.Geometric.RegularOrbit
