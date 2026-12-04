import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergTypeB2
import Langlands.GroupTheory.UniversalCentralExtension

/-! # Lifting the Steinberg relations to central extensions of the torus-defect quotient

Let `q : E → G` be a central extension of the torus-defect quotient `G` of the Steinberg
presentation of an indecomposable root system of rank at least two, over a field that is
infinite or has more than four elements. Following Steinberg (Lectures on Chevalley groups,
Chapter 7, proof of Theorem 10), the elements `X_r(t) = [ĥ_r(a₀), x̂_r(t / (a₀² - 1))]`, where
the hats denote arbitrary preimages, satisfy the relations (A) and (B) of the Steinberg group.
Hence the projection of the Steinberg group to `G` factors through `q`.

The proof differs from Steinberg's in two places. The commutators of the lifts of a single
root line are shown to vanish either by torus scaling, when some coroot pairs with the root to
`±1`, or otherwise (long roots of type `B₂` and `C_n`) by the `B₂` computation of the
torus-defect quotient. The coefficients of the commutator relations are never computed: the
relation (B) for `X` is deduced from (B) in `G` through the injectivity of the matrix
representation on closed positive root subgroups (Steinberg, Lemma 36), by downward induction
on the height of the pair of roots. -/

noncomputable section

universe u

open scoped commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}

local notation "opp" => negIndex P

section CentralLifts

variable {E G : Type*} [Group E] [Group G] {q : E →* G} (hq : IsCentralExtension q)

/-- A chosen preimage of an element under a central extension. -/
def centralLift (g : G) : E := Function.surjInv hq.1 g

theorem map_centralLift (g : G) : q (centralLift hq g) = g := Function.surjInv_eq hq.1 g

/-- The commutator of preimages of two elements under a central extension; it does not depend
on the preimages. -/
def liftCommutator (g z : G) : E := ⁅centralLift hq g, centralLift hq z⁆

theorem liftCommutator_eq {a c : E} {g z : G} (ha : q a = g) (hc : q c = z) :
    liftCommutator hq g z = ⁅a, c⁆ :=
  hq.commutatorElement_eq_of_map_eq (by rw [map_centralLift, ha]) (by rw [map_centralLift, hc])

theorem map_liftCommutator (g z : G) : q (liftCommutator hq g z) = ⁅g, z⁆ := by
  rw [liftCommutator, map_commutatorElement, map_centralLift, map_centralLift]

include hq in
theorem mem_center_of_map_eq_one {e : E} (he : q e = 1) : e ∈ Subgroup.center E :=
  hq.2 (MonoidHom.mem_ker.mpr he)

theorem liftCommutator_mem_center {g z : G} (h : ⁅g, z⁆ = 1) :
    liftCommutator hq g z ∈ Subgroup.center E :=
  mem_center_of_map_eq_one hq (by rw [map_liftCommutator, h])

theorem conj_liftCommutator (e : E) (g z : G) :
    e * liftCommutator hq g z * e⁻¹ =
      liftCommutator hq (q e * g * (q e)⁻¹) (q e * z * (q e)⁻¹) := by
  rw [liftCommutator, conjugate_commutatorElement]
  refine (liftCommutator_eq hq ?_ ?_).symm <;>
    rw [map_mul, map_mul, map_inv, map_centralLift]

theorem liftCommutator_mul_left {g g' z : G} (h : ⁅g', z⁆ = 1) :
    liftCommutator hq (g * g') z = liftCommutator hq g' z * liftCommutator hq g z := by
  rw [liftCommutator_eq hq (a := centralLift hq g * centralLift hq g') (c := centralLift hq z)
      (by rw [map_mul, map_centralLift, map_centralLift]) (map_centralLift hq z),
    commutatorElement_mul_left_eq_conj_mul]
  change centralLift hq g * liftCommutator hq g' z * (centralLift hq g)⁻¹ *
    liftCommutator hq g z = _
  rw [Subgroup.mem_center_iff.mp (liftCommutator_mem_center hq h), mul_inv_cancel_right]

theorem liftCommutator_mul_right {g z z' : G} (h : ⁅g, z'⁆ = 1) :
    liftCommutator hq g (z * z') = liftCommutator hq g z * liftCommutator hq g z' := by
  rw [liftCommutator_eq hq (a := centralLift hq g) (c := centralLift hq z * centralLift hq z')
      (map_centralLift hq g) (by rw [map_mul, map_centralLift, map_centralLift]),
    commutatorElement_mul_right_eq_mul_conj]
  change liftCommutator hq g z * centralLift hq z * liftCommutator hq g z' *
    (centralLift hq z)⁻¹ = _
  rw [mul_assoc (liftCommutator hq g z),
    Subgroup.mem_center_iff.mp (liftCommutator_mem_center hq h), ← mul_assoc,
    mul_inv_cancel_right]

omit [Group G] in
theorem mul_conj_of_commute {a b c : E} (h : Commute b c) : a * b * c * b⁻¹ = a * c := by
  rw [mul_assoc a, h.eq, ← mul_assoc, mul_inv_cancel_right]

/-- The commutator of preimages is additive in the second variable as soon as the first
preimage of the second variable commutes with the second commutator. -/
theorem liftCommutator_mul_right_of_commute {g z z' : G}
    (h : Commute (centralLift hq z) ⁅centralLift hq g, centralLift hq z'⁆) :
    liftCommutator hq g (z * z') = liftCommutator hq g z * liftCommutator hq g z' := by
  show _ = ⁅centralLift hq g, centralLift hq z⁆ * ⁅centralLift hq g, centralLift hq z'⁆
  rw [liftCommutator_eq hq (a := centralLift hq g) (c := centralLift hq z * centralLift hq z')
      (map_centralLift hq g) (by rw [map_mul, map_centralLift, map_centralLift]),
    commutatorElement_mul_right_eq_mul_conj, mul_conj_of_commute h]

theorem commute_of_liftCommutator_eq_one {a c : E} (h : liftCommutator hq (q a) (q c) = 1) :
    Commute a c :=
  commutatorElement_eq_one_iff_commute.mp (by rwa [liftCommutator_eq hq rfl rfl] at h)

omit [Group G] in
/-- Conjugation of a product of two central elements with other factors. -/
theorem conj_mul_of_mem_center {z z' : E} (hz : z ∈ Subgroup.center E)
    (hz' : z' ∈ Subgroup.center E) (g p p' : E) :
    g * (z * p) * g⁻¹ * (z' * p') = z * z' * (g * p * g⁻¹ * p') := by
  have h1 := Subgroup.mem_center_iff.mp hz g
  have h2 := Subgroup.mem_center_iff.mp hz' (g * p * g⁻¹)
  calc g * (z * p) * g⁻¹ * (z' * p') = g * z * p * g⁻¹ * (z' * p') := by group
    _ = z * (g * p * g⁻¹ * z') * p' := by rw [h1]; group
    _ = z * (z' * (g * p * g⁻¹)) * p' := by rw [h2]
    _ = z * z' * (g * p * g⁻¹ * p') := by group

omit [Group G] in
theorem conj_mul_inv (e a c : E) : e * (a * c⁻¹) * e⁻¹ = e * a * e⁻¹ * (e * c * e⁻¹)⁻¹ := by
  group

end CentralLifts

/-- An additive map from a field to a group that is invariant under multiplication by a
scalar different from one is trivial. -/
theorem eq_one_of_add_of_smul_invariant {k : Type*} [Field k] {Γ : Type*} [Group Γ]
    {F : k → Γ} (hadd : ∀ s t, F (s + t) = F s * F t) {μ : k} (hμ : μ ≠ 1)
    (hscale : ∀ t, F (μ * t) = F t) (t : k) : F t = 1 := by
  have h0 : F 0 = 1 := by
    have e := hadd 0 0
    rw [add_zero] at e
    exact mul_eq_left.mp e.symm
  have key : ∀ s, F ((μ - 1) * s) = 1 := by
    intro s
    have e := hadd (μ * s) (-s)
    rw [hscale] at e
    have e2 := hadd s (-s)
    rw [add_neg_cancel, h0] at e2
    rw [show (μ - 1) * s = μ * s + -s by ring, e, ← e2]
  have := key (t / (μ - 1))
  rwa [mul_div_cancel₀ _ (sub_ne_zero.mpr hμ)] at this

section Roots

variable [Finite J] [P.IsReduced] {k : Type u} [Field k]

/-- Over a field that is infinite or has more than four elements there is a unit `v` with
`v ≠ 1` and `v² - v + 1 ≠ 0`. -/
theorem exists_unit_ne_one_quadratic (hsize : Infinite k ∨ 4 < Nat.card k) :
    ∃ v : kˣ, (v : k) ≠ 1 ∧ (v : k) ^ 2 - v + 1 ≠ 0 := by
  let Q : Polynomial k := (Polynomial.X - Polynomial.C 1) *
    (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 1)
  have hQ : Q ≠ 0 := by
    intro h0
    have e := congrArg (Polynomial.eval (0 : k)) h0
    simp [Q] at e
  have hdeg : Q.natDegree ≤ 3 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.X - Polynomial.C (1 : k)).natDegree ≤ 1 :=
      (Polynomial.natDegree_X_sub_C 1).le
    have h2 : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 : k)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact (Polynomial.natDegree_X_pow 2).le
      · exact Polynomial.natDegree_X_le.trans (by norm_num)
      · exact (Polynomial.natDegree_C 1).le.trans (by norm_num)
    omega
  obtain ⟨v, hv⟩ := exists_unit_eval_ne_zero hQ hdeg hsize
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hv
  exact ⟨v, sub_ne_zero.mp (left_ne_zero_of_mul hv), right_ne_zero_of_mul hv⟩

/-- A root that is a positive multiple of another root equals it. -/
theorem eq_of_root_eq_nsmul {r γ : J} {i : ℕ} (hi : 1 ≤ i) (hr : P.root r = i • P.root γ) :
    r = γ := by
  have hp := pairing_of_root_eq_add (P := P) (r := r) (i := γ) (j := γ) (m := i) (n := 0)
    (by rw [hr, zero_smul, add_zero]) γ
  rw [RootPairing.pairing_same] at hp
  have hb := pairing_bound (P := P) r γ
  have hi1 : i = 1 := by omega
  subst hi1
  exact P.root.injective (by rw [hr, one_smul])

/-- There is no commutator term for a root with itself. -/
theorem isEmpty_commutatorTerm_self (i : J) : IsEmpty (CommutatorTerm P i i) := by
  refine ⟨fun q => ?_⟩
  have hp := pairing_of_root_eq_add q.root_eq i
  rw [RootPairing.pairing_same] at hp
  have hb := pairing_bound (P := P) q.root i
  have := q.i_pos
  have := q.j_pos
  omega

omit [Finite J] [P.IsReduced] in
/-- Torus scales are multiplicative along sums of roots. -/
theorem torusScale_of_root {r γ δ : J} {i j : ℕ}
    (hr : P.root r = i • P.root γ + j • P.root δ) (m : J) (a : kˣ) :
    torusScale (P := P) m a r =
      torusScale (P := P) m a γ ^ i * torusScale (P := P) m a δ ^ j := by
  simp only [torusScale, hr, ofAdd_add, ofAdd_nsmul, map_mul, map_pow]

/-- For two roots `γ ≠ ±δ` there is a product of two torus words that fixes the root line of
`δ` and moves the root line of `γ`. -/
theorem exists_separating_torus (hsize : Infinite k ∨ 4 < Nat.card k) {γ δ : J} (hδγ : δ ≠ γ)
    (hδo : δ ≠ opp γ) :
    ∃ a c : kˣ, torusScale (P := P) γ a δ * torusScale (P := P) δ c δ = 1 ∧
      torusScale (P := P) γ a γ * torusScale (P := P) δ c γ ≠ 1 := by
  simp only [torusScale_eq, RootPairing.pairing_same]
  obtain ⟨h0, h3, hiff⟩ := pairing_mul_le_three (P := P) hδγ hδo
  by_cases hp : P.pairing δ γ = 0
  · obtain ⟨v, hv⟩ := exists_unit_zpow_ne_one hsize (m := 2) (by norm_num) (by norm_num)
    refine ⟨v, 1, ?_, ?_⟩
    · rw [hp, zpow_zero, one_zpow, one_mul]
    · rw [one_zpow, mul_one]
      exact hv
  · have hp' : P.pairing γ δ ≠ 0 := fun e => hp (hiff.mp e)
    have hpos : P.pairing γ δ * P.pairing δ γ ≠ 0 := mul_ne_zero hp' hp
    obtain ⟨v, hv⟩ := exists_unit_zpow_ne_one hsize (m := 4 - P.pairing γ δ * P.pairing δ γ)
      (by generalize P.pairing γ δ * P.pairing δ γ = z at h0 h3 hpos ⊢; omega)
      (by generalize P.pairing γ δ * P.pairing δ γ = z at h0 h3 hpos ⊢; omega)
    refine ⟨v ^ (2 : ℤ), v ^ (-P.pairing δ γ), ?_, ?_⟩
    · rw [← zpow_mul, ← zpow_mul, ← zpow_add,
        show 2 * P.pairing δ γ + -P.pairing δ γ * 2 = 0 by ring, zpow_zero]
    · rw [← zpow_mul, ← zpow_mul, ← zpow_add,
        show (2 : ℤ) * 2 + -P.pairing δ γ * P.pairing γ δ =
          4 - P.pairing γ δ * P.pairing δ γ by ring]
      exact hv

end Roots

section LiftDef

variable {b : P.Base} [Finite J] [P.IsReduced] {D : ChevalleyLieData P b} {k : Type u} [Field k]
  {E : Type*} [Group E] {q : E →* ChevQuotient D k} (hq : IsCentralExtension q)

/-- The lifted root element `X_r(t) = [ĥ_r(a₀), x̂_r(t / (a₀² - 1))]` in a central extension of
the torus-defect quotient. -/
def liftX (a₀ : kˣ) (r : J) (t : k) : E :=
  liftCommutator hq (h D r a₀) (x D r (t / (((a₀ ^ (2 : ℤ) : kˣ) : k) - 1)))

/-- Preimages of root elements of one root commute once the commutators of the chosen
preimages vanish. -/
theorem commute_of_root_lifts {r : J}
    (hd : ∀ s t : k, liftCommutator hq (x D r s) (x D r t) = 1) {e e' : E} {s t : k}
    (he : q e = x D r s) (he' : q e' = x D r t) : Commute e e' :=
  commute_of_liftCommutator_eq_one hq (by rw [he, he']; exact hd s t)

end LiftDef

section Lifting

variable {b : P.Base} [Finite J] [P.IsReduced] {D : ChevalleyLieData P b} {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k) (hconn : b.cartanMatrix.IsIndecomposable)
  [Nontrivial b.support] [Module.Finite ℤ X] [Module.Free ℤ X]
  {E : Type*} [Group E] {q : E →* ChevQuotient D k} (hq : IsCentralExtension q)

local notation "SD" => chevalleySteinbergData D SteinbergRank.atLeastTwo

include M hconn in
theorem torusPair_conj_x (m n : J) (a c : kˣ) (r : J) (t : k) :
    h D m a * h D n c * x D r t * (h D m a * h D n c)⁻¹ =
      x D r (((torusScale (P := P) m a r * torusScale (P := P) n c r : kˣ) : k) * t) := by
  rw [show h D m a * h D n c * x D r t * (h D m a * h D n c)⁻¹ =
      h D m a * (h D n c * x D r t * (h D n c)⁻¹) * (h D m a)⁻¹ by group,
    torusWord_conj_x D M hconn, torusWord_conj_x D M hconn, Units.val_mul, mul_assoc]

include M hconn in
theorem torusPair_commute (m n r : J) (a c v : kˣ) :
    Commute (h D m a * h D n c) (h D r v) :=
  (torusWord_commute D M hconn m r a v).mul_left (torusWord_commute D M hconn n r c v)

include M hconn in
theorem map_liftX {a₀ : kˣ} (ha₀ : a₀ ^ (2 : ℤ) ≠ 1) (r : J) (t : k) :
    q (liftX hq a₀ r t) = x D r t := by
  have hc : ((a₀ ^ (2 : ℤ) : kˣ) : k) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun e => ha₀ (Units.val_eq_one.mp e)
  rw [liftX, map_liftCommutator, commutatorElement_def, torusWord_conj_x D M hconn,
    torusScale_eq, RootPairing.pairing_same, ← x_neg, ← x_add]
  congr 1
  rw [show ∀ A B : k, A * B + -B = (A - 1) * B from fun A B => by ring, mul_div_cancel₀ _ hc]

include M hconn in
/-- Conjugation of the lifted root elements by a preimage of a product of two torus words. -/
theorem conj_liftX (a₀ : kˣ) {e : E} {m n : J} {a c : kˣ} (he : q e = h D m a * h D n c)
    (r : J) (t : k) :
    e * liftX hq a₀ r t * e⁻¹ = liftX hq a₀ r
      (((torusScale (P := P) m a r * torusScale (P := P) n c r : kˣ) : k) * t) := by
  unfold liftX
  rw [conj_liftCommutator, he, (torusPair_commute M hconn m n r a c a₀).eq, mul_inv_cancel_right,
    torusPair_conj_x M hconn, mul_div_assoc]

include M hconn in
/-- Root additivity (A) for the lifted root elements of a root whose root elements have
commuting preimages. -/
theorem liftX_add {a₀ : kˣ} {r : J}
    (hd : ∀ s t : k, liftCommutator hq (x D r s) (x D r t) = 1) (s t : k) :
    liftX hq a₀ r (s + t) = liftX hq a₀ r s * liftX hq a₀ r t := by
  unfold liftX
  rw [add_div, x_add]
  apply liftCommutator_mul_right_of_commute hq
  rw [commutatorElement_def]
  refine Commute.mul_right ?_ ?_
  · refine commute_of_root_lifts hq hd (map_centralLift hq _)
      (t := ((torusScale (P := P) r a₀ r : kˣ) : k) * (t / (((a₀ ^ (2 : ℤ) : kˣ) : k) - 1))) ?_
    rw [map_mul, map_mul, map_inv, map_centralLift, map_centralLift, torusWord_conj_x D M hconn]
  · exact (commute_of_root_lifts hq hd (map_centralLift hq _) (map_centralLift hq _)).inv_right

include M hconn in
/-- If the root elements of two roots `γ ≠ ±δ` commute, so do their preimages. -/
theorem liftCommutator_x_eq_one_of_commute (hsize : Infinite k ∨ 4 < Nat.card k) {γ δ : J}
    (hδγ : δ ≠ γ) (hδo : δ ≠ opp γ) (hcomm : ∀ t u : k, Commute (x D γ t) (x D δ u))
    (t u : k) : liftCommutator hq (x D γ t) (x D δ u) = 1 := by
  have hcen : ∀ t, liftCommutator hq (x D γ t) (x D δ u) ∈ Subgroup.center E := fun t =>
    liftCommutator_mem_center hq (commutatorElement_eq_one_iff_commute.mpr (hcomm t u))
  obtain ⟨a, c, h1, h2⟩ := exists_separating_torus (P := P) hsize hδγ hδo
  obtain ⟨e, he⟩ := hq.1 (h D γ a * h D δ c)
  refine eq_one_of_add_of_smul_invariant (F := fun t => liftCommutator hq (x D γ t) (x D δ u))
    (fun s s' => ?_) (μ := ((torusScale (P := P) γ a γ * torusScale (P := P) δ c γ : kˣ) : k))
    (fun e' => h2 (Units.val_eq_one.mp e')) (fun s => ?_) t
  · rw [x_add, liftCommutator_mul_left hq (commutatorElement_eq_one_iff_commute.mpr (hcomm s' u))]
    exact Subgroup.mem_center_iff.mp (hcen s) _
  · have hc := Subgroup.mem_center_iff.mp (hcen s) e
    rw [← mul_inv_cancel_right (liftCommutator hq (x D γ s) (x D δ u)) e, ← hc,
      conj_liftCommutator, he, torusPair_conj_x M hconn, torusPair_conj_x M hconn, h1,
      Units.val_one, one_mul]

include M hconn in
/-- The preimages of the root elements of a root `α` commute when some coroot pairs with `α`
to one. -/
theorem liftCommutator_diag_of_pairing_one (hsize : Infinite k ∨ 4 < Nat.card k) {α γ : J}
    (hαγ : P.pairing α γ = 1) (s t : k) : liftCommutator hq (x D α s) (x D α t) = 1 := by
  have hc : ∀ s t : k, Commute (x D α s) (x D α t) := fun s t => by
    show x D α s * x D α t = x D α t * x D α s
    rw [← x_add, ← x_add, add_comm]
  have hcen : ∀ s t : k, liftCommutator hq (x D α s) (x D α t) ∈ Subgroup.center E :=
    fun s t => liftCommutator_mem_center hq (commutatorElement_eq_one_iff_commute.mpr (hc s t))
  have hscale : ∀ (v : kˣ) (s t : k), liftCommutator hq (x D α ((v : k) * s))
      (x D α ((v : k) * t)) = liftCommutator hq (x D α s) (x D α t) := by
    intro v s t
    obtain ⟨e, he⟩ := hq.1 (h D γ v)
    have hce := Subgroup.mem_center_iff.mp (hcen s t) e
    rw [← mul_inv_cancel_right (liftCommutator hq (x D α s) (x D α t)) e, ← hce,
      conj_liftCommutator, he, torusWord_conj_x D M hconn, torusWord_conj_x D M hconn,
      torusScale_eq, hαγ, zpow_one]
  have hadd1 : ∀ s s' t : k, liftCommutator hq (x D α (s + s')) (x D α t) =
      liftCommutator hq (x D α s) (x D α t) * liftCommutator hq (x D α s') (x D α t) := by
    intro s s' t
    rw [x_add, liftCommutator_mul_left hq (commutatorElement_eq_one_iff_commute.mpr (hc s' t))]
    exact Subgroup.mem_center_iff.mp (hcen s t) _
  have hadd2 : ∀ s t t' : k, liftCommutator hq (x D α s) (x D α (t + t')) =
      liftCommutator hq (x D α s) (x D α t) * liftCommutator hq (x D α s) (x D α t') := by
    intro s t t'
    rw [x_add, liftCommutator_mul_right hq (commutatorElement_eq_one_iff_commute.mpr (hc s t'))]
  obtain ⟨v, hv1, hv2⟩ := exists_unit_ne_one_quadratic hsize
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hw : (1 : k) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have hρ : ((1 : k) - v)⁻¹ + (v : k)⁻¹ ≠ 1 := by
    intro hρ1
    rw [inv_add_inv hw hv0, div_eq_one_iff_eq (mul_ne_zero hw hv0)] at hρ1
    apply hv2
    linear_combination hρ1
  refine eq_one_of_add_of_smul_invariant (F := fun t => liftCommutator hq (x D α s) (x D α t))
    (hadd2 s) hρ (fun t' => ?_) t
  have e1 : liftCommutator hq (x D α ((v : k) * s)) (x D α t') =
      liftCommutator hq (x D α s) (x D α ((v : k)⁻¹ * t')) := by
    rw [← hscale v s ((v : k)⁻¹ * t'), mul_inv_cancel_left₀ hv0]
  have e2 : liftCommutator hq (x D α ((1 - (v : k)) * s)) (x D α t') =
      liftCommutator hq (x D α s) (x D α ((1 - (v : k))⁻¹ * t')) := by
    rw [← hscale (Units.mk0 (1 - (v : k)) hw) s ((1 - (v : k))⁻¹ * t')]
    simp only [Units.val_mk0, mul_inv_cancel_left₀ hw]
  symm
  rw [add_mul, hadd2, ← e1, ← e2, ← hadd1, ← add_mul, sub_add_cancel, one_mul]

include M hconn in
/-- The preimages of the root elements of the long root `α` of a `B₂` configuration commute. -/
theorem liftCommutator_diag_of_b2 (hsize : Infinite k ∨ 4 < Nat.card k) {α a : J}
    (hαa : P.pairing α a = 2) (haα : P.pairing a α = 1) (s t : k) :
    liftCommutator hq (x D α s) (x D α t) = 1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hL3 : ∀ r ∈ ({a, P.reflectionPerm a α, opp (P.reflectionPerm α a)} : Set J),
      ∀ u v : k, liftCommutator hq (x D α u) (x D r v) = 1 := by
    intro r hr u v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    have hne : r ≠ α ∧ r ≠ opp α := by
      rcases hr with rfl | rfl | rfl
      exacts [⟨n5, n8⟩, ⟨n6, n9⟩, ⟨n7, n10⟩]
    exact liftCommutator_x_eq_one_of_commute M hconn hq hsize hne.1 hne.2
      (fun u v => b2_commute_alpha hαa haα D hr u v) u v
  have hle : rootsSub D {a, P.reflectionPerm a α, opp (P.reflectionPerm α a)} ≤
      (Subgroup.centralizer {centralLift hq (x D α t)}).map q := by
    apply rootsSub_le D
    intro r hr v
    refine Subgroup.mem_map.mpr ⟨centralLift hq (x D r v), ?_, map_centralLift hq _⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hcm := hL3 r hr t v
    rw [liftCommutator] at hcm
    exact (commutatorElement_eq_one_iff_commute.mp hcm).eq.symm
  obtain ⟨e, he, hqe⟩ := Subgroup.mem_map.mp (hle (b2_x_mem hαa haα D M hconn s))
  rw [liftCommutator_eq hq hqe (map_centralLift hq _)]
  exact commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_centralizer_singleton_iff.mp he)

include M hconn in
/-- The preimages of the root elements of any root commute. -/
theorem liftCommutator_diag (hsize : Infinite k ∨ 4 < Nat.card k) (α : J) (s t : k) :
    liftCommutator hq (x D α s) (x D α t) = 1 := by
  by_cases hgood : ∃ γ, P.pairing α γ = 1 ∨ P.pairing α γ = -1
  · obtain ⟨γ, h1 | h1⟩ := hgood
    · exact liftCommutator_diag_of_pairing_one M hconn hq hsize h1 s t
    · exact liftCommutator_diag_of_pairing_one M hconn hq hsize (γ := opp γ)
        (by rw [pairing_opp_right, h1, neg_neg]) s t
  · simp only [not_exists, not_or] at hgood
    obtain ⟨a, hαa, haα⟩ := exists_b2_partner (b := b) hconn hgood
    exact liftCommutator_diag_of_b2 M hconn hq hsize hαa haα s t

include M hconn in
/-- The inductive step for the relation (B) of the lifted root elements: if (B) holds for all
pairs of roots of positive height whose heights add up to more than those of `γ` and `δ`,
then it holds for `γ` and `δ`. -/
theorem liftX_commutator_step (hsize : Infinite k ∨ 4 < Nat.card k) {a₀ : kˣ}
    (ha₀ : a₀ ^ (2 : ℤ) ≠ 1) {θ : X →+ ℤ} {γ δ : J} (hγ : 0 < θ (P.root γ))
    (hδ : 0 < θ (P.root δ)) (hδγ : δ ≠ γ)
    (ih : ∀ r₁ r₂ : J, 0 < θ (P.root r₁) → 0 < θ (P.root r₂) → r₂ ≠ r₁ →
      θ (P.root γ) + θ (P.root δ) < θ (P.root r₁) + θ (P.root r₂) →
      ∀ (h₁₂ : r₂ ≠ (SD).opposite r₁) (s t : k),
        ⁅liftX hq a₀ r₁ s, liftX hq a₀ r₂ t⁆ = (SD).commutatorProduct (liftX hq a₀) r₁ r₂ h₁₂ s t)
    (hne : δ ≠ (SD).opposite γ) (s u : k) :
    ⁅liftX hq a₀ γ s, liftX hq a₀ δ u⁆ = (SD).commutatorProduct (liftX hq a₀) γ δ hne s u := by
  classical
  have hδo : δ ≠ opp γ := hne
  have hy : ∀ r t, q (liftX hq a₀ r t) = x D r t := map_liftX M hconn hq ha₀
  have hdiag := liftCommutator_diag M hconn hq hsize
  have hadd : ∀ r s t, liftX hq a₀ r (s + t) = liftX hq a₀ r s * liftX hq a₀ r t :=
    fun r => liftX_add M hconn hq (hdiag r)
  have hdiagX : ∀ r s t, ⁅liftX hq a₀ r s, liftX hq a₀ r t⁆ = 1 := fun r s t => by
    rw [← liftCommutator_eq hq (hy r s) (hy r t), hdiag]
  -- the closed positive set of roots `iγ + jδ` with `i ≥ 1`
  let T : Set J := {r | ∃ i j : ℕ, 1 ≤ i ∧ P.root r = i • P.root γ + j • P.root δ}
  have hθT : ∀ {r : J} {i j : ℕ}, P.root r = i • P.root γ + j • P.root δ →
      θ (P.root r) = i * θ (P.root γ) + j * θ (P.root δ) := by
    intro r i j hr
    rw [hr, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have hγT : γ ∈ T := ⟨1, 0, le_rfl, by rw [one_smul, zero_smul, add_zero]⟩
  have hT : IsClosedPositive P θ T := by
    constructor
    · rintro r ⟨i, j, hi, hr⟩
      rw [hθT hr]
      have : (0 : ℤ) < i * θ (P.root γ) := mul_pos (by exact_mod_cast hi) hγ
      have : (0 : ℤ) ≤ j * θ (P.root δ) := mul_nonneg (by positivity) hδ.le
      linarith
    · rintro r₁ ⟨i₁, j₁, hi₁, h₁⟩ r₂ ⟨i₂, j₂, hi₂, h₂⟩ r m n hm hn hr
      refine ⟨m * i₁ + n * i₂, m * j₁ + n * j₂, by nlinarith, ?_⟩
      rw [hr, h₁, h₂]
      simp only [add_smul, mul_smul, smul_add]
      abel
  have hterms : {r | ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ P.root r = a • P.root γ + c • P.root δ} ⊆ T := by
    rintro r ⟨a, c, ha, -, hr⟩
    exact ⟨a, c, ha, hr⟩
  have hroot1 : ∀ {r : J} {i : ℕ}, 1 ≤ i → P.root r = i • P.root γ + 0 • P.root δ → r = γ := by
    intro r i hi hr
    rw [zero_smul, add_zero] at hr
    exact eq_of_root_eq_nsmul hi hr
  have hCT : CommutatorClosed P (liftX hq a₀) T T := by
    rintro r₁ ⟨i₁, j₁, hi₁, h₁⟩ r₂ ⟨i₂, j₂, hi₂, h₂⟩ h₁₂ s' t'
    by_cases hr : r₂ = r₁
    · subst hr
      rw [hdiagX]
      exact Subgroup.one_mem _
    · have hlt : θ (P.root γ) + θ (P.root δ) < θ (P.root r₁) + θ (P.root r₂) := by
        rw [hθT h₁, hθT h₂]
        by_cases hj : j₁ = 0 ∧ j₂ = 0
        · exfalso
          rw [hj.1] at h₁
          rw [hj.2] at h₂
          exact hr ((hroot1 hi₂ h₂).trans (hroot1 hi₁ h₁).symm)
        · have hj' : 1 ≤ j₁ + j₂ := by omega
          have e1 : (2 : ℤ) * θ (P.root γ) ≤ ((i₁ : ℤ) + i₂) * θ (P.root γ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ i₁ + i₂)) hγ.le
          have e2 : θ (P.root δ) ≤ ((j₁ : ℤ) + j₂) * θ (P.root δ) :=
            le_mul_of_one_le_left hδ.le (by exact_mod_cast hj')
          nlinarith
      rw [ih r₁ r₂ (hT.pos r₁ ⟨i₁, j₁, hi₁, h₁⟩) (hT.pos r₂ ⟨i₂, j₂, hi₂, h₂⟩) hr hlt h₁₂ s' t']
      exact commutatorProduct_mem_rootSpan _ D .atLeastTwo h₁₂ s' t'
  have hinj := injOn_rootSpan (liftX hq a₀) D ((matrixProjection D M).comp q) hT
    (fun j _ => hadd j) hCT (fun j _ t => by rw [MonoidHom.comp_apply, hy, matrixProjection_x])
  -- the right side of (B) and its image in the torus-defect quotient
  let Pr : k → E := fun t => (SD).commutatorProduct (liftX hq a₀) γ δ hne t u
  have hPr_mem : ∀ t, Pr t ∈ rootSpan (liftX hq a₀) T := fun t =>
    rootSpan_mono _ hterms (commutatorProduct_mem_rootSpan _ D .atLeastTwo hne t u)
  have hqPr : ∀ t, q (Pr t) = ⁅x D γ t, x D δ u⁆ := by
    intro t
    show q ((SD).commutatorProduct (liftX hq a₀) γ δ hne t u) = _
    rw [SteinbergPresentationData.map_commutatorProduct]
    have hfun : (fun r s => q (liftX hq a₀ r s)) = x D := funext fun r => funext fun s => hy r s
    rw [hfun]
    exact ((TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations (F := k) SD).2
      γ δ hne t u).symm
  have hcocycle : ∀ t t', liftX hq a₀ γ t * Pr t' * (liftX hq a₀ γ t)⁻¹ * Pr t = Pr (t + t') := by
    intro t t'
    have hγmem := y_mem_rootSpan (liftX hq a₀) hγT t
    refine hinj (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hγmem (hPr_mem t'))
      (Subgroup.inv_mem _ hγmem)) (hPr_mem t)) (hPr_mem (t + t')) ?_
    simp only [MonoidHom.comp_apply]
    congr 1
    rw [map_mul, map_mul, map_mul, map_inv, hy, hqPr, hqPr, hqPr, x_add,
      commutatorElement_mul_left_eq_conj_mul]
  -- the defect of (B), a central additive function of the first parameter
  let Dft : k → E := fun t => ⁅liftX hq a₀ γ t, liftX hq a₀ δ u⁆ * (Pr t)⁻¹
  have hDc : ∀ t, Dft t ∈ Subgroup.center E := fun t => mem_center_of_map_eq_one hq (by
    show q (⁅liftX hq a₀ γ t, liftX hq a₀ δ u⁆ * (Pr t)⁻¹) = 1
    rw [map_mul, map_inv, map_commutatorElement, hy, hy, hqPr, mul_inv_cancel])
  have hc : ∀ t, ⁅liftX hq a₀ γ t, liftX hq a₀ δ u⁆ = Dft t * Pr t := fun t =>
    (inv_mul_cancel_right _ _).symm
  have hDadd : ∀ t t', Dft (t + t') = Dft t * Dft t' := by
    intro t t'
    have key : ⁅liftX hq a₀ γ (t + t'), liftX hq a₀ δ u⁆ = Dft t' * Dft t * Pr (t + t') := by
      rw [hadd, commutatorElement_mul_left_eq_conj_mul, hc t', hc t,
        conj_mul_of_mem_center (hDc t') (hDc t), hcocycle]
    show ⁅liftX hq a₀ γ (t + t'), liftX hq a₀ δ u⁆ * (Pr (t + t'))⁻¹ = Dft t * Dft t'
    rw [key, mul_inv_cancel_right]
    exact Subgroup.mem_center_iff.mp (hDc t) (Dft t')
  -- the defect is invariant under a torus scaling that moves `γ` and fixes `δ`
  obtain ⟨a, c, h1, h2⟩ := exists_separating_torus (P := P) hsize hδγ hδo
  obtain ⟨μ, hμ⟩ : ∃ μ : kˣ, torusScale (P := P) γ a γ * torusScale (P := P) δ c γ = μ :=
    ⟨_, rfl⟩
  rw [hμ] at h2
  obtain ⟨e, he⟩ := hq.1 (h D γ a * h D δ c)
  have hconjy : ∀ r t, e * liftX hq a₀ r t * e⁻¹ = liftX hq a₀ r
      (((torusScale (P := P) γ a r * torusScale (P := P) δ c r : kˣ) : k) * t) :=
    conj_liftX M hconn hq a₀ he
  have hroot : ∀ q' ∈ termList D γ δ hne,
      ((torusScale (P := P) γ a q'.root * torusScale (P := P) δ c q'.root : kˣ) : k) =
        (μ : k) ^ q'.i := by
    intro q' _
    rw [torusScale_of_root q'.root_eq γ a, torusScale_of_root q'.root_eq δ c, mul_mul_mul_comm,
      ← mul_pow, ← mul_pow, h1, one_pow, mul_one, hμ, Units.val_pow_eq_pow_val]
  have hconjPr : ∀ t, e * Pr t * e⁻¹ = Pr ((μ : k) * t) := by
    intro t
    show e * (SD).commutatorProduct (liftX hq a₀) γ δ hne t u * e⁻¹ =
      (SD).commutatorProduct (liftX hq a₀) γ δ hne ((μ : k) * t) u
    rw [commutatorProduct_eq_terms D (liftX hq a₀) .atLeastTwo hne,
      commutatorProduct_eq_terms D (liftX hq a₀) .atLeastTwo hne, ← MulAut.conj_apply,
      map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q' hq'
    simp only [Function.comp_apply, MulAut.conj_apply]
    rw [hconjy, hroot q' hq']
    congr 1
    simp only [CommutatorTerm.parameter]
    ring
  have hμ1 : (μ : k) ≠ 1 := fun e' => h2 (Units.val_eq_one.mp e')
  have hDscale : ∀ t, Dft ((μ : k) * t) = Dft t := by
    intro t
    have hce := Subgroup.mem_center_iff.mp (hDc t) e
    calc Dft ((μ : k) * t) = e * Dft t * e⁻¹ := by
          show ⁅liftX hq a₀ γ ((μ : k) * t), liftX hq a₀ δ u⁆ * (Pr ((μ : k) * t))⁻¹ =
            e * (⁅liftX hq a₀ γ t, liftX hq a₀ δ u⁆ * (Pr t)⁻¹) * e⁻¹
          rw [conj_mul_inv, conjugate_commutatorElement, hconjy, hconjy, hμ, h1, Units.val_one,
            one_mul, hconjPr]
      _ = Dft t := by rw [hce, mul_inv_cancel_right]
  have hD1 : ⁅liftX hq a₀ γ s, liftX hq a₀ δ u⁆ * (Pr s)⁻¹ = 1 :=
    eq_one_of_add_of_smul_invariant hDadd hμ1 hDscale s
  exact mul_inv_eq_one.mp hD1

include M hconn in
/-- The relation (B) for the lifted root elements of two distinct nonopposite roots. -/
theorem liftX_commutator_of_ne (hsize : Infinite k ∨ 4 < Nat.card k) {a₀ : kˣ}
    (ha₀ : a₀ ^ (2 : ℤ) ≠ 1) {γ δ : J} (hδγ : δ ≠ γ) (hne : δ ≠ (SD).opposite γ) (s u : k) :
    ⁅liftX hq a₀ γ s, liftX hq a₀ δ u⁆ = (SD).commutatorProduct (liftX hq a₀) γ δ hne s u := by
  have hδo : δ ≠ opp γ := hne
  obtain ⟨θ, hγ, hδ⟩ := exists_height_pos_pos (P := P) hδo
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ r : J, θ (P.root r) ≤ N := by
    let _ : Fintype J := Fintype.ofFinite J
    exact ⟨∑ r, |θ (P.root r)|, fun r => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun r => |θ (P.root r)|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ r))⟩
  have main : ∀ n : ℕ, ∀ γ' δ' : J, (2 * N - θ (P.root γ') - θ (P.root δ')).toNat = n →
      0 < θ (P.root γ') → 0 < θ (P.root δ') → δ' ≠ γ' →
      ∀ (h' : δ' ≠ (SD).opposite γ') (s u : k),
        ⁅liftX hq a₀ γ' s, liftX hq a₀ δ' u⁆ =
          (SD).commutatorProduct (liftX hq a₀) γ' δ' h' s u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro γ' δ' hn hγ' hδ' hδγ' h' s u
      refine liftX_commutator_step M hconn hq hsize ha₀ hγ' hδ' hδγ' ?_ h' s u
      intro r₁ r₂ h₁ h₂ h₂₁ hlt h₁₂ s' t'
      have := hN r₁
      have := hN r₂
      have := hN γ'
      have := hN δ'
      exact ih _ (by omega) r₁ r₂ rfl h₁ h₂ h₂₁ h₁₂ s' t'
  exact main _ γ δ rfl hγ hδ hδγ hne s u

include M hconn hq in
/-- The projection of the Steinberg group onto the torus-defect quotient factors through every
central extension of the torus-defect quotient. -/
theorem exists_hom_comp_eq_toQuot (hsize : Infinite k ∨ 4 < Nat.card k) :
    ∃ f : StGroup D k →* E, q.comp f = toQuot D := by
  obtain ⟨a₀, ha₀⟩ := exists_unit_zpow_ne_one hsize (m := 2) (by norm_num) (by norm_num)
  have hdiag := liftCommutator_diag M hconn hq hsize
  have hrel : (SD).SatisfiesSteinbergRelations (liftX hq a₀) := by
    unfold SteinbergPresentationData.SatisfiesSteinbergRelations
    refine ⟨fun α s t => (liftX_add M hconn hq (hdiag α) s t).symm, ?_⟩
    intro α β hαβ s t
    by_cases hβα : β = α
    · subst hβα
      rw [← liftCommutator_eq hq (map_liftX M hconn hq ha₀ _ s) (map_liftX M hconn hq ha₀ _ t),
        hdiag, commutatorProduct_eq_terms D _ .atLeastTwo hαβ]
      symm
      apply List.prod_eq_one
      intro g hg
      obtain ⟨q', -, rfl⟩ := List.mem_map.mp hg
      exact ((isEmpty_commutatorTerm_self _).false q').elim
    · exact liftX_commutator_of_ne M hconn hq hsize ha₀ hβα hαβ s t
  refine ⟨SteinbergGroup.evaluate _ (liftX hq a₀) hrel, SteinbergGroup.hom_ext _ fun α t => ?_⟩
  rw [MonoidHom.comp_apply, SteinbergGroup.evaluate_rootGenerator, map_liftX M hconn hq ha₀,
    toQuot_stX]

end Lifting

end Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg
