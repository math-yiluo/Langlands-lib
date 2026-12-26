import Langlands.Endoscopy.Weighted.RootOrders
import Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof

/-! # Restriction of the orders of extremal vectors: proof

The orders of the symmetric factors of two normalizations of one generic
vector are compared one wall at a time. Near a point of the selected wall
avoiding all the other walls, the factors over the other walls and the
symmetric cofactors are units, so only the powers of the selected wall remain.
-/

noncomputable section
open Classical Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm TorusCancellation

universe t e

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

/-- Points off the wall of a nonzero character are dense: perturb one
coordinate on which the character is nontrivial. -/
private lemma dense_off {β : I → ℤ} (h : β ≠ 0) : Dense {x : Torus F I | eval β x ≠ 1} := by
  obtain ⟨i,hi⟩ : ∃ i, β i ≠ 0 := by simpa [funext_iff] using h
  intro x
  by_cases hx : eval β x = 1
  · rw [mem_closure_iff_nhds]
    intro U hU
    let a (z : Fˣ) : Torus F I := fun l => if l = i then z else 1
    have hcont : Continuous (fun z => x * a z) := by
      refine continuous_const.mul (continuous_pi fun l => ?_)
      by_cases he : l = i <;> simp [a,he]
      · exact continuous_id
      · exact continuous_const
    have hne : {z : Fˣ | x * a z ∈ U} ∈ 𝓝 (1 : Fˣ) :=
      hcont.continuousAt (by simpa [show a 1 = 1 by ext l; simp [a]] using hU)
    have hh : Units.val '' {z : Fˣ | x * a z ∈ U} ∈ 𝓝 (1 : F) :=
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).image_mem_nhds.mpr hne
    obtain ⟨y,⟨z,hz,rfl⟩,_,hn,_⟩ := ((show ∀ᶠ y in 𝓝[≠] (1 : F), y ∈ Units.val ''
      {z : Fˣ | x * a z ∈ U} from nhdsWithin_le_nhds hh).and
        (symmetricPower F (β i).natAbs (Int.natAbs_pos.mpr hi))).exists
    refine ⟨x * a z,hz,?_⟩
    have ha : eval β (a z) = z ^ β i := by
      unfold eval
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [a]
      · intro l _ hl
        simp [a,hl]
    change eval β (x * a z) ≠ 1
    rw [eval_mul,hx,one_mul,ha]
    intro e
    have ez : (z : F) ^ (β i).natAbs = 1 := by
      simpa using congrArg Units.val (pow_natAbs_eq_one.mpr e)
    exact hn (by simp [ez])
  · exact subset_closure hx

omit [Fintype J] in
/-- Points off finitely many walls of nonzero characters are dense. -/
private lemma dense_many (s : Finset J) (β : J → I → ℤ) (h : ∀ i ∈ s, β i ≠ 0) :
    Dense {x : Torus F I | ∀ i ∈ s, eval (β i) x ≠ 1} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hd := dense_off (F := F) (h i (Finset.mem_insert_self _ _))
    have ho : IsOpen {x : Torus F I | eval (β i) x ≠ 1} :=
      isOpen_ne_fun (continuous_torusEval _) continuous_const
    simpa [Set.ofPred_and] using hd.inter_of_isOpen_left
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) ho

/-- Arbitrarily close to one there are points of the wall of a primitive
character `α j` off the walls of all the other characters, none of which is
an integral multiple of `α j`. They are retractions onto the wall of points
avoiding the walls of the restricted characters. -/
private lemma isolate {α : J → I → ℤ} (j : J) (h : Primitive (α j))
    (hs : ∀ i, i ≠ j → ∀ r : ℤ, α i ≠ r • α j) {P : Torus F I → Prop}
    (hp : ∀ᶠ a in 𝓝 1, P a) :
    ∃ a, P a ∧ wall (α j) a = 0 ∧ ∀ i, i ≠ j → wall (α i) a ≠ 0 := by
  obtain ⟨ν,hν⟩ := h
  let β (i : J) := α i + (-(∑ l, α i l * ν l)) • α j
  have hh (i) (hi : i ∈ Finset.univ.erase j) : β i ≠ 0 := by
    intro he
    apply hs i (Finset.mem_erase.mp hi).1 (∑ l, α i l * ν l)
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left he
  have ht := (continuous_wallRetract (F := F) (α j) ν).tendsto' 1 1 (wallRetract_one _ _)
  obtain ⟨x,hx,hx'⟩ := (dense_many (F := F) _ β hh).inter_nhds_nonempty (ht.eventually hp)
  refine ⟨wallRetract (α j) ν x,hx',?_,?_⟩
  · simp [wall,torusEval_wallRetract_self hν]
  · intro i hi he
    apply hx i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
    rw [show β i = _ from rfl,torusEval_add,torusEval_zsmul,← torusEval_wallRetract]
    exact Units.ext (sub_eq_zero.mp he)

/-- The cofactor of the wall `b^β - 1` in `(b^β)^n - (b^β)^{-n}`. -/
private def unitFactor (β : I → ℤ) (n : ℕ) (b : Torus F I) : F :=
  (1 + (eval β b : F)⁻¹) * symmetricCofactor n (eval β b : F)

omit [CharZero F] in
private lemma continuous_unitFactor (β : I → ℤ) (n : ℕ) :
    Continuous (unitFactor (F := F) β n) := by
  have hc := Units.continuous_val.comp (continuous_torusEval (F := F) β)
  change Continuous (fun b : Torus F I => (eval β b : F)) at hc
  unfold unitFactor symmetricCofactor
  refine (continuous_const.add (hc.inv₀ fun a => (eval β a).ne_zero)).mul ?_
  exact ((continuous_finsetSum _ fun i _ => (hc.pow 2).pow i).mul hc).div
    (hc.pow n) (fun a => pow_ne_zero _ (eval β a).ne_zero)

/-- At one the cofactor is `2n`, nonzero in characteristic zero. -/
private lemma unitFactor_ne (β : I → ℤ) {n : ℕ} (hn : 0 < n) :
    unitFactor β n (1 : Torus F I) ≠ 0 := by
  simp only [unitFactor,torusEval_one,Units.val_one,inv_one,symmetricCofactor_one]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne')

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private lemma split_factor (β : I → ℤ) (n : ℕ) (b : Torus F I) :
    (eval β b : F) ^ n - ((eval β b : F) ^ n)⁻¹ = wall β b * unitFactor β n b := by
  rw [pow_sub_inv_pow_eq n (eval β b).ne_zero]
  unfold unitFactor wall
  rw [← mul_assoc,mul_add,mul_one,sub_mul _ _ (eval β b : F)⁻¹,
    mul_inv_cancel₀ (eval β b).ne_zero,one_mul]
  ring

/-- The product of symmetric factors with the powers of the wall of `α j`
removed. -/
private def rest (α : J → I → ℤ) (j : J) (q : K → J) (n e : K → ℕ) (a : Torus F I) :=
  ∏ k, ((if q k = j then 1 else wall (α (q k)) a) * unitFactor (α (q k)) (n k) a) ^ e k

omit [Fintype J] [CharZero F] in
private lemma continuous_rest (α : J → I → ℤ) (j : J) (q : K → J) (n e : K → ℕ) :
    Continuous (rest (F := F) α j q n e) := by
  refine continuous_finsetProd _ fun k _ => Continuous.pow (Continuous.mul ?_ (continuous_unitFactor _ _)) _
  by_cases h : q k = j
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact continuous_wall _

omit [Fintype J] in
private lemma rest_ne (α : J → I → ℤ) (j : J) (q : K → J) (n e : K → ℕ) (hn : ∀ k, 0 < n k) :
    ∀ᶠ a in 𝓝 (1 : Torus F I), (∀ i, i ≠ j → wall (α i) a ≠ 0) → rest α j q n e a ≠ 0 := by
  have h : ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ k, unitFactor (α (q k)) (n k) a ≠ 0 :=
    eventually_all.mpr fun k => (continuous_unitFactor _ _).continuousAt.eventually_ne (unitFactor_ne _ (hn k))
  filter_upwards [h] with a ha hw
  refine Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (mul_ne_zero ?_ (ha k))
  split
  · exact one_ne_zero
  · exact hw _ ‹_›

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [Fintype J] in
/-- The wall of `α j` enters the product to the total order of the fiber over `j`. -/
private lemma split_order (α : J → I → ℤ) (j : J) (q : K → J) (n e : K → ℕ) (a : Torus F I) :
    rootOrderProduct (α ∘ q) n e a = (wall (α j) a) ^ (∑ k with q k = j, e k) * rest α j q n e a := by
  unfold rootOrderProduct rest
  rw [Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [split_factor]
  by_cases h : q k = j <;> simp [h,mul_pow]

/-- If `w^d f = w^e g` on a dense set near one, for the wall `w` of `α j` and
continuous `f, g`, and `f` does not vanish near one off the other walls, then
`e ≤ d`. Otherwise cancellation off the wall and continuity give
`f = w^{e-d} g` near one, which vanishes at the points of `isolate`. -/
private lemma compare_one {α : J → I → ℤ} (j : J) (hp : Primitive (α j))
    (hs : ∀ i, i ≠ j → ∀ r : ℤ, α i ≠ r • α j)
    {U : Set (Torus F I)} (hu : Dense U) {κ : Type} {f g : Torus F I → κ → F}
    (hf : Continuous f) (hg : Continuous g) {d e : ℕ}
    (hn : ∀ᶠ a in 𝓝 1, (∀ i, i ≠ j → wall (α i) a ≠ 0) → f a ≠ 0)
    (h : ∀ᶠ a in 𝓝[U] 1, wall (α j) a ^ d • f a = wall (α j) a ^ e • g a) : e ≤ d := by
  by_contra! hlt
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt hlt
  have he : e = d + (r + 1) := by omega
  have hα : α j ≠ 0 := by
    obtain ⟨ν,hν⟩ := hp
    intro hzero
    simp [hzero] at hν
  have hd : Dense {x : Torus F I | eval (α j) x ≠ 1} := dense_off hα
  have hd' := hu.inter_of_isOpen_right hd (isOpen_ne_fun (continuous_torusEval _) continuous_const)
  let g' := fun a => wall (α j) a ^ (r+1) • g a
  have hg' : Continuous g' := ((continuous_wall _).pow _).smul hg
  have hf' : ∀ᶠ a in 𝓝 1, f a = g' a := by
    rw [eventually_nhdsWithin_iff,eventually_nhds_iff] at h
    obtain ⟨V,hV,hVo,h1⟩ := h
    rw [eventually_nhds_iff]
    refine ⟨V,?_,hVo,h1⟩
    have hcl : closure (V ∩ (U ∩ {x : Torus F I | eval (α j) x ≠ 1})) ⊆ {b | f b = g' b} := by
      refine (isClosed_eq hf hg').closure_subset_iff.mpr ?_
      intro a ha
      have hw : wall (α j) a ≠ 0 := fun heq => ha.2.2 (Units.ext (sub_eq_zero.mp heq))
      have hh := hV a ha.1 ha.2.1
      rw [he,pow_add,mul_smul] at hh
      exact funext fun i => mul_left_cancel₀ (pow_ne_zero d hw) (congrFun hh i)
    exact fun a ha => hcl (hd'.open_subset_closure_inter hVo ha)
  obtain ⟨a,⟨hf₀,hne⟩,hw,ho⟩ := isolate j hp hs (hf'.and hn)
  apply hne ho
  simpa [g',hw] using hf₀

/-- The scalar assertion of `RootOrdersStatement`. -/
private lemma root_orders {α : J → I → ℤ} {m : J → ℕ} {q : K → J} {n : K → ℕ}
    (hp : ∀ j, Primitive (α j)) (hs : ∀ i j, i ≠ j → ∀ r : ℤ, α i ≠ r • α j)
    (hm : ∀ j, 0 < m j) (hn : ∀ k, 0 < n k)
    (d : J → ℕ) (e : K → ℕ) (hv : CommonOrbitVector F α m d q n e) (j : J) :
    d j = ∑ k with q k = j, e k := by
  obtain ⟨κ,U,v,f,g,hu,hf,hg,hf₁,hg₁,h⟩ := hv
  let A := rest (F := F) α j id m d
  let B := rest (F := F) α j q n e
  have hcA : Continuous A := continuous_rest _ _ _ _ _
  have hcB : Continuous B := continuous_rest _ _ _ _ _
  have h₁ : ∀ᶠ a in 𝓝 1, (∀ i, i ≠ j → wall (α i) a ≠ 0) → A a • g a ≠ 0 := by
    filter_upwards [rest_ne (F := F) α j id m d hm, hg.continuousAt.eventually_ne hg₁] with a ha hb hw
    exact smul_ne_zero (ha hw) hb
  have h₂ : ∀ᶠ a in 𝓝 1, (∀ i, i ≠ j → wall (α i) a ≠ 0) → B a • f a ≠ 0 := by
    filter_upwards [rest_ne (F := F) α j q n e hn, hf.continuousAt.eventually_ne hf₁] with a ha hb hw
    exact smul_ne_zero (ha hw) hb
  have he : ∀ᶠ a in 𝓝[U] 1, wall (α j) a ^ d j • (A a • g a) =
      wall (α j) a ^ (∑ k with q k = j, e k) • (B a • f a) := by
    filter_upwards [h] with a ha
    have hA : rootOrderProduct α m d a = wall (α j) a ^ d j * A a := by
      simpa [A,Finset.sum_filter] using split_order α j id m d a
    rw [← mul_smul,← mul_smul,← hA,show B a = _ from rfl,← split_order α j q n e a,ha.1,ha.2]
    exact smul_comm _ _ _
  exact le_antisymm (compare_one j (hp j) (fun i => hs i j) hu (hcB.smul hf) (hcA.smul hg) h₂
    (he.mono fun _ e => e.symm)) (compare_one j (hp j) (fun i => hs i j) hu (hcA.smul hg) (hcB.smul hf) h₁ he)

/-- Mœglin–Waldspurger II.1.3 (1)–(2): the orders of the symmetric factors of
two normalizations of a common generic vector add along the fibers of the
restriction, and so do order vectors detected by a separating family of
weights. -/
theorem rootOrders : RootOrdersStatement.{t,e} := by
  intro F _ _ _ _ _ I J K _ _ _ α m q n hp hs hm hn
  refine ⟨root_orders hp hs hm hn,?_⟩
  intro V _ _ x y Λ wt sep hv j
  apply sub_eq_zero.mp
  apply sep
  intro l
  obtain ⟨d,e,hd,he,h⟩ := hv l
  rw [map_sub,map_sum,← hd,root_orders hp hs hm hn d e h j,Nat.cast_sum]
  simp only [he,sub_self]

end Langlands.Endoscopy.Weighted.Unramified
