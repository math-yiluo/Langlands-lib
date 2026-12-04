import Langlands.Covering.KazhdanPatterson.IntegralTorusLift
import Langlands.Covering.KazhdanPatterson.SplitMonomialKernel

/-! # Monomial lifts with entries in a subgroup on which the coroot defects vanish -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective)
open GeneralLinear (monomialRepresentative monomialRepresentative_entry)
open GeneralLinear.Iwasawa (diagonalUnits)
open Group.CoxeterQuotient

section Monomial

variable {F : Type*} [Field F] {r : ℕ}

/-- Determinant-one monomial matrices whose nonzero entries lie in `V`. -/
def slMonomialOn (r : ℕ) (V : Subgroup Fˣ) : Subgroup (SpecialLinearGroup (Fin (r + 1)) F) where
  carrier := {g | ∃ (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → Fˣ),
    toGL g = monomialRepresentative w d ∧ ∀ j, d j ∈ V}
  one_mem' := ⟨1, 1, by simp [monomialRepresentative], fun _ => V.one_mem⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨w, d, ha, hd⟩ := ha
    obtain ⟨v, t, hb, ht⟩ := hb
    exact ⟨w * v, (fun j => d (v j)) * t, by rw [map_mul, ha, hb, mul_monomialRepresentative],
      fun j => V.mul_mem (hd _) (ht j)⟩
  inv_mem' {a} ha := by
    obtain ⟨w, d, ha, hd⟩ := ha
    let b (j : Fin (r + 1)) := (d (w⁻¹ j))⁻¹
    refine ⟨w⁻¹, b, ?_, fun j => V.inv_mem (hd _)⟩
    rw [map_inv, ha]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [mul_monomialRepresentative, mul_inv_cancel]
    have hb : (fun j => d (w⁻¹ j)) * b = 1 := by
      funext j
      simp [b]
    rw [hb]
    simp [monomialRepresentative]

theorem slMonomialOn_le (V : Subgroup Fˣ) : slMonomialOn r V ≤ slMonomialSubgroup r F :=
  fun _ ⟨w, d, h, _⟩ => ⟨w, d, h⟩

/-- A monomial matrix determines its permutation and its column entries. -/
theorem monomialRepresentative_injective {n : ℕ} {w v : Equiv.Perm (Fin n)}
    {d t : Fin n → Fˣ} (h : monomialRepresentative w d = monomialRepresentative v t) :
    w = v ∧ d = t := by
  have key (j : Fin n) : v j = w j ∧ d j = t j := by
    have hj := congrArg (fun g : GeneralLinear n F => g (w j) j) h
    simp only [monomialRepresentative_entry] at hj
    by_cases hv : v j = w j
    · rw [ite_eq_left hv] at hj
      exact ⟨hv, Units.ext hj⟩
    · rw [ite_eq_right hv] at hj
      exact absurd hj (d j).ne_zero
  exact ⟨Equiv.ext fun j => (key j).1.symm, funext fun j => (key j).2⟩

end Monomial

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  {V : Subgroup Fˣ} (h : HasTrivialCorootDefectsOn e hq he hc hk V)

include h in
/-- On parameters from `V` the coroot word of each root is multiplicative. -/
theorem rootCorootPowerLift_mul_of_mem {i j : Fin (r + 1)} (hij : i ≠ j) {a b : Fˣ}
    (ha : a ∈ V) (hb : b ∈ V) :
    rootCorootPowerLift e hq hij (a * b) =
      rootCorootPowerLift e hq hij a * rootCorootPowerLift e hq hij b :=
  (integralCorootHom e hq he hc hk h hij).map_mul ⟨a, ha⟩ ⟨b, hb⟩

include h in
/-- Conjugation by an element over a monomial matrix with entries in `V` permutes the coroot
words with parameters in `V`, without rescaling. -/
theorem conj_rootCorootPowerLift_of_mem (g : W) (w : Equiv.Perm (Fin (r + 1)))
    (d : Fin (r + 1) → Fˣ) (hg : toGL (q g) = monomialRepresentative w d) (hd : ∀ j, d j ∈ V)
    {i j : Fin (r + 1)} (hij : i ≠ j) {a : Fˣ} (ha : a ∈ V) :
    g * rootCorootPowerLift e hq hij a * g⁻¹ = rootCorootPowerLift e hq (w.injective.ne hij) a := by
  rw [monomial_conj_rootCorootPowerLift e hq hc hk g w d hg hij a, mul_comm (d i / d j) a,
    rootCorootPowerLift_mul_of_mem e hq he hc hk h _ ha (V.div_mem (hd i) (hd j)),
    mul_inv_cancel_right]

/-- The lifted diagonal subgroup with parameters in `V`. -/
abbrev integralTorus : Subgroup W := (integralTorusLift e hq he hc hk h).range

include h in
private theorem rootCorootPowerLift_mem_integralTorus_of_lt {i j : Fin (r + 1)} (hij : i < j)
    {a : Fˣ} (ha : a ∈ V) :
    rootCorootPowerLift e hq hij.ne a ∈ integralTorus e hq he hc hk h := by
  have aux (n : ℕ) : ∀ (i j : Fin (r + 1)) (hij : i < j), j.val - i.val = n →
      rootCorootPowerLift e hq hij.ne a ∈ integralTorus e hq he hc hk h := by
    induction n with
    | zero => intro i j hij hn; omega
    | succ n ih =>
      intro i j hij hn
      let k : Fin r := ⟨i.val, by omega⟩
      have hklt : i < k.succ := by
        change i.val < k.succ.val
        simp [k]
      have hk_mem : rootCorootPowerLift e hq hklt.ne a ∈ integralTorus e hq he hc hk h :=
        ⟨Pi.mulSingle k ⟨a, ha⟩, integralTorusLift_mulSingle e hq he hc hk h k ⟨a, ha⟩⟩
      by_cases hj : k.succ = j
      · simpa only [← hj] using hk_mem
      · have hne : k.succ.val ≠ j.val := fun hval => hj (Fin.ext hval)
        have hkj : k.succ < j := by
          change k.succ.val < j.val
          have : k.succ.val = i.val + 1 := rfl
          omega
        rw [rootCorootPowerLift_concat e hq he hc hk hklt.ne hkj.ne hij.ne]
        have : j.val - k.succ.val = n := by
          have : k.succ.val = i.val + 1 := rfl
          omega
        exact Subgroup.mul_mem _ (ih _ _ hkj this) hk_mem
  exact aux _ i j hij rfl

include h in
/-- In rank at least two every coroot word with parameter in `V` lies in the lifted
diagonal subgroup. -/
theorem rootCorootPowerLift_mem_integralTorus (hr : 2 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j)
    {a : Fˣ} (ha : a ∈ V) :
    rootCorootPowerLift e hq hij a ∈ integralTorus e hq he hc hk h := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact rootCorootPowerLift_mem_integralTorus_of_lt e hq he hc hk h hlt ha
  · have hcard : 3 ≤ ENat.card (Fin (r + 1)) := by
      rw [ENat.card_eq_coe_natCard, Nat.card_fin]
      exact_mod_cast Nat.succ_le_succ hr
    obtain ⟨k, hki, hkj⟩ := ENat.exists_ne_ne_of_three_le hcard i j
    have h₁ := rootCorootPowerLift_concat e hq he hc hk hij hkj.symm hki.symm a
    have h₂ := rootCorootPowerLift_concat e hq he hc hk hij.symm hki.symm hkj.symm a
    have hmul : rootCorootPowerLift e hq hij.symm a * rootCorootPowerLift e hq hij a = 1 := by
      apply mul_left_cancel (a := rootCorootPowerLift e hq hki.symm a)
      rw [← mul_assoc, ← h₂, ← h₁, mul_one]
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact Subgroup.inv_mem _ (rootCorootPowerLift_mem_integralTorus_of_lt e hq he hc hk h hgt ha)

include h in
/-- In rank at least two, conjugation by an element over a monomial matrix with entries
in `V` preserves the lifted diagonal subgroup. -/
theorem conj_mem_integralTorus (hr : 2 ≤ r) {g : W} (hg : q g ∈ slMonomialOn r V) {x : W}
    (hx : x ∈ integralTorus e hq he hc hk h) : g * x * g⁻¹ ∈ integralTorus e hq he hc hk h := by
  obtain ⟨w, d, hgd, hd⟩ := hg
  obtain ⟨τ, rfl⟩ := hx
  let T := integralTorus e hq he hc hk h
  let S : Subgroup (Fin r → V) :=
    (T.comap (MulAut.conj g).toMonoidHom).comap (integralTorusLift e hq he hc hk h)
  have hprod : ∏ i : Fin r, Pi.mulSingle i (τ i) ∈ S := by
    apply Subgroup.prod_mem
    intro i _
    change g * integralTorusLift e hq he hc hk h (Pi.mulSingle i (τ i)) * g⁻¹ ∈ T
    rw [integralTorusLift_mulSingle,
      conj_rootCorootPowerLift_of_mem e hq he hc hk h g w d hgd hd _ (τ i).property]
    exact rootCorootPowerLift_mem_integralTorus e hq he hc hk h hr _ (τ i).property
  rw [Finset.univ_prod_mulSingle] at hprod
  exact hprod

include h in
theorem integralTorus_le_slMonomialOn :
    integralTorus e hq he hc hk h ≤ (slMonomialOn r V).comap q := by
  rintro _ ⟨τ, rfl⟩
  exact ⟨1, _, toGL_integralTorusLift e hq he hc hk h τ,
    simpleCorootCoordinates_symm_apply_mem τ⟩

theorem simpleWeyl_mem_slMonomialOn (hneg : (-1 : Fˣ) ∈ V) (i : Fin r) :
    q ((powerMonomialLiftData e hq he).simpleWeyl i) ∈ slMonomialOn r V := by
  refine ⟨simpleSwap i, fun j => if j = i.succ then (-1 : Fˣ) else 1, ?_, fun j => ?_⟩
  · rw [(powerMonomialLiftData e hq he).simpleWeyl_projects, toGL_simpleWeylMatrix]
  · show (if j = i.succ then (-1 : Fˣ) else 1) ∈ V
    split_ifs
    · exact hneg
    · exact V.one_mem

section Generated

variable (hneg : (-1 : Fˣ) ∈ V)

private abbrev monomialCover (q : W →* SpecialLinearGroup (Fin (r + 1)) F) (V : Subgroup Fˣ) :
    Subgroup W :=
  (slMonomialOn r V).comap q

private def integralTorusIn : Subgroup (monomialCover q V) :=
  (integralTorus e hq he hc hk h).subgroupOf (monomialCover q V)

private def coveredSimpleWeylOn (i : Fin r) : monomialCover q V :=
  ⟨(powerMonomialLiftData e hq he).simpleWeyl i, simpleWeyl_mem_slMonomialOn e hq he hneg i⟩

private def coveredPermutationOn : monomialCover q V →* Equiv.Perm (Fin (r + 1)) :=
  slMonomialPermutation.comp ((q.comp (monomialCover q V).subtype).codRestrict
    (slMonomialSubgroup r F) fun g => slMonomialOn_le V g.property)

private theorem coveredPermutationOn_apply (g : monomialCover q V)
    {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → Fˣ}
    (hg : toGL (q g.val) = monomialRepresentative w d) : coveredPermutationOn g = w :=
  slMonomialPermutation_apply_of_monomial _ hg

/-- The subgroup generated by the lifted diagonal with parameters in `V` and the canonical
simple Weyl lifts. -/
def integralMonomial : Subgroup W :=
  (generatedBy (integralTorusIn e hq he hc hk h) (coveredSimpleWeylOn e hq he hneg)).map
    (monomialCover q V).subtype

theorem integralMonomial_le_slMonomialOn :
    integralMonomial e hq he hc hk h hneg ≤ (slMonomialOn r V).comap q := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem integralTorus_le_integralMonomial :
    integralTorus e hq he hc hk h ≤ integralMonomial e hq he hc hk h hneg := by
  intro x hx
  let y : monomialCover q V := ⟨x, integralTorus_le_slMonomialOn e hq he hc hk h hx⟩
  exact ⟨y, Subgroup.mem_sup_left (show y ∈ integralTorusIn e hq he hc hk h from hx), rfl⟩

theorem simpleWeyl_mem_integralMonomial (i : Fin r) :
    (powerMonomialLiftData e hq he).simpleWeyl i ∈ integralMonomial e hq he hc hk h hneg :=
  ⟨coveredSimpleWeylOn e hq he hneg i,
    Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩), rfl⟩

/-- A subgroup containing the lifted diagonal and the simple Weyl lifts contains the
generated monomial subgroup. -/
theorem integralMonomial_le (P : Subgroup W) (hT : integralTorus e hq he hc hk h ≤ P)
    (hR : ∀ i, (powerMonomialLiftData e hq he).simpleWeyl i ∈ P) :
    integralMonomial e hq he hc hk h hneg ≤ P := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sup_le
  · intro a ha
    exact hT ha
  · exact (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hR i)

theorem weylLift_mem_integralMonomial (w : Equiv.Perm (Fin (r + 1))) :
    (powerMonomialLiftData e hq he).weylLift w ∈ integralMonomial e hq he hc hk h hneg := by
  rw [MonomialLiftData.weylLift]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact simpleWeyl_mem_integralMonomial e hq he hc hk h hneg i

/-- In rank at least two the Weyl lift of a simple root with parameter in `V` lies in the
generated monomial subgroup. -/
theorem simpleRootWeyl_mem_integralMonomial (hr : 2 ≤ r) (k : Fin r) {a : Fˣ} (ha : a ∈ V) :
    rootWeylPowerLift e hq k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne a ∈
      integralMonomial e hq he hc hk h hneg := by
  let M := integralMonomial e hq he hc hk h hneg
  have hd := integralTorus_le_integralMonomial e hq he hc hk h hneg
    (rootCorootPowerLift_mem_integralTorus e hq he hc hk h hr (Fin.castSucc_lt_succ (i := k)).ne ha)
  have hm := simpleWeyl_mem_integralMonomial e hq he hc hk h hneg k
  have hprod := M.mul_mem hd (M.inv_mem hm)
  change rootCorootPowerLift e hq (Fin.castSucc_lt_succ (i := k)).ne a *
    (rootWeylPowerLift e hq k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne (-1))⁻¹ ∈ M
    at hprod
  rwa [rootWeylPowerLift_neg e hq he hc hk, inv_inv, rootCorootPowerLift,
    inv_mul_cancel_right] at hprod

/-- In rank at least two the Weyl lift of the negative of a simple root with parameter in `V`
lies in the generated monomial subgroup. -/
theorem oppositeSimpleRootWeyl_mem_integralMonomial (hr : 2 ≤ r) (k : Fin r) {a : Fˣ}
    (ha : a ∈ V) :
    rootWeylPowerLift e hq k.succ k.castSucc (Fin.castSucc_lt_succ (i := k)).ne.symm a ∈
      integralMonomial e hq he hc hk h hneg := by
  let m := (powerMonomialLiftData e hq he).simpleWeyl k
  let M := integralMonomial e hq he hc hk h hneg
  let w := simpleSwap k
  let d (j : Fin (r + 1)) : Fˣ := if j = k.succ then -1 else 1
  have hd : toGL (q m) = monomialRepresentative w d := by
    rw [(powerMonomialLiftData e hq he).simpleWeyl_projects, toGL_simpleWeylMatrix]
  have h₁ : w k.castSucc = k.succ := by simp [w, simpleSwap]
  have h₂ : w k.succ = k.castSucc := by simp [w, simpleSwap]
  have hscale : d k.castSucc / d k.succ * (-a) = a := by
    simp [d, (Fin.castSucc_lt_succ (i := k)).ne]
  have heq := monomial_conj_rootWeylPowerLift e hq hc hk m w d hd _ _
    (Fin.castSucc_lt_succ (i := k)).ne (-a)
  simp only [h₁, h₂, hscale] at heq
  rw [← heq]
  have hm := simpleWeyl_mem_integralMonomial e hq he hc hk h hneg k
  have hna : -a ∈ V := by
    rw [← neg_one_mul]
    exact V.mul_mem hneg ha
  exact M.mul_mem (M.mul_mem hm (simpleRootWeyl_mem_integralMonomial e hq he hc hk h hneg hr k hna))
    (M.inv_mem hm)

private theorem integralTorusIn_normal (hr : 2 ≤ r) :
    (integralTorusIn e hq he hc hk h).Normal := by
  constructor
  intro a ha b
  exact conj_mem_integralTorus e hq he hc hk h hr b.property ha

private theorem integralTorusIn_le_ker :
    integralTorusIn e hq he hc hk h ≤ (coveredPermutationOn (q := q) (V := V)).ker := by
  intro a ha
  obtain ⟨τ, hτ⟩ : ∃ τ, integralTorusLift e hq he hc hk h τ = a.val := ha
  rw [MonoidHom.mem_ker]
  apply coveredPermutationOn_apply
  rw [← hτ]
  exact toGL_integralTorusLift e hq he hc hk h τ

/-- In rank at least two, an element of the generated monomial subgroup lying over a
diagonal matrix lies in the lifted diagonal subgroup. Modulo the lifted diagonal the simple
Weyl lifts satisfy the Coxeter presentation of the permutation group. -/
theorem mem_integralTorus_of_mem_integralMonomial (hr : 2 ≤ r) {g : W}
    (hg : g ∈ integralMonomial e hq he hc hk h hneg) {d : Fin (r + 1) → Fˣ}
    (hgd : toGL (q g) = monomialRepresentative 1 d) : g ∈ integralTorus e hq he hc hk h := by
  let H := integralTorusIn e hq he hc hk h
  let : H.Normal := integralTorusIn_normal e hq he hc hk h hr
  let m := coveredSimpleWeylOn e hq he hneg
  let a := fun i : Fin r => QuotientGroup.mk' H (m i)
  have hsquare (i : Fin r) : a i * a i = 1 := by
    rw [← map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    change (powerMonomialLiftData e hq he).simpleWeyl i *
      (powerMonomialLiftData e hq he).simpleWeyl i ∈ integralTorus e hq he hc hk h
    rw [powSimpleWeyl_sq e hq he hc hk]
    exact rootCorootPowerLift_mem_integralTorus e hq he hc hk h hr _ hneg
  have hbraid (i j : Fin r) (hij : (i : ℕ) + 1 = j) : a i * a j * a i = a j * a i * a j := by
    simp only [a, ← map_mul]
    apply congrArg (QuotientGroup.mk' H)
    exact Subtype.ext (powerSimpleWeyl_braid_of_adjacent e hq he hc hk hij)
  have hcomm (i j : Fin r) (hij : (i : ℕ) + 1 < j) : Commute (a i) (a j) := by
    change a i * a j = a j * a i
    simp only [a, ← map_mul]
    apply congrArg (QuotientGroup.mk' H)
    exact Subtype.ext (powerSimpleWeyl_commute_of_separated e hq he hc hk hij).eq
  have hforward (i j : Fin r) (hij : i < j) : (a i * a j) ^ (CoxeterMatrix.A r) i j = 1 := by
    have hn : ¬ (j : ℕ) + 1 = i := by omega
    change (a i * a j) ^ (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 1
    by_cases hj : (i : ℕ) + 1 = j
    · simp only [hij.ne, ite_false, hj, or_true, ite_true]
      calc
        _ = (a i * a j * a i) * (a j * a i * a j) := by rw [pow_three]; group
        _ = (a j * a i * a j) * (a j * a i * a j) := by rw [hbraid i j hj]
        _ = a j * a i * (a j * a j) * a i * a j := by group
        _ = a j * (a i * a i) * a j := by rw [hsquare, mul_one]; group
        _ = 1 := by rw [hsquare, mul_one, hsquare]
    · simp only [hij.ne, ite_false, hn, hj, or_self]
      rw [(hcomm i j (by omega)).mul_pow, pow_two, pow_two, hsquare, hsquare, one_mul]
  have hrel : (CoxeterMatrix.A r).IsLiftable a := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hforward i j hij
    · rw [CoxeterMatrix.diagonal, pow_one, hsquare]
    · have hswap : (a j * a i)⁻¹ = a i * a j := by
        rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_left (hsquare i),
          ← eq_inv_of_mul_eq_one_left (hsquare j)]
      rw [(CoxeterMatrix.A r).symmetric i j, ← hswap, inv_pow, hforward j i hji, inv_one]
  have hm (i : Fin r) : coveredPermutationOn (m i) = (typeAWeylCoxeterSystem r).simple i := by
    rw [typeAWeylCoxeterSystem_simple]
    apply coveredPermutationOn_apply
    change toGL (q ((powerMonomialLiftData e hq he).simpleWeyl i)) = _
    rw [(powerMonomialLiftData e hq he).simpleWeyl_projects, toGL_simpleWeylMatrix]
  have hker := generatedBy_inf_ker_eq (typeAWeylCoxeterSystem r) H m coveredPermutationOn
    (integralTorusIn_le_ker e hq he hc hk h) hm hrel
  obtain ⟨x, hx, rfl⟩ := hg
  have hπ : coveredPermutationOn x = 1 := coveredPermutationOn_apply x hgd
  have hxH : x ∈ H :=
    hker ▸ (show x ∈ generatedBy H m ⊓ coveredPermutationOn.ker from ⟨hx, hπ⟩)
  exact hxH

end Generated

end Langlands.KazhdanPatterson
