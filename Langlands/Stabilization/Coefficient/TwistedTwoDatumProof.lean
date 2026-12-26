import Langlands.Stabilization.Coefficient.TwistedTwoDatum
import Langlands.Endoscopy.Data.SL2EllipticTorus

/-! # Geometry of the orthogonal representative for twisted GL₂ -/

noncomputable section

namespace Langlands.Stabilization.Coefficient.TwistedTwoDatumProof

open Endoscopy.Parameter Endoscopy.Data Shimura.KottwitzDual Matrix Doubling TwistedTwo
open scoped Classical Pointwise

lemma torus_val (z : ℂˣ) : (torus z).val = TwistedTwo.diag z := rfl

lemma continuous_torus : Continuous torus := by
  rw [Units.continuous_iff]
  constructor <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp [torus, TwistedTwo.diag] <;>
    first | exact Units.continuous_val | exact Units.continuous_val.inv₀ Units.ne_zero | fun_prop

lemma torus_inj : Function.Injective torus := by
  intro z t h
  exact Units.ext (congrArg (fun g : ComplexGL 2 => g.val 0 0) h)

lemma reflection_sq : reflection * reflection = 1 := mul_inv_cancel reflection

lemma reflect_torus (z : ℂˣ) : reflection * torus z = torus z⁻¹ * reflection := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, torus_val, TwistedTwo.diag, Matrix.mul_apply, Fin.sum_univ_two, -map_inv]

lemma sign_pin : sign * signedAntidiagonalUnit 2 ℂ = -reflection := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, sign, signedAntidiagonalUnit, signedAntidiagonal, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.rev]

lemma orth_iff (g : ComplexGL 2) : sign * twist 2 ℂ g = g * sign ↔
    g.val * reflection.val * g.valᵀ = reflection.val := by
  rw [twist_apply, ← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_assoc g sign,
    sign_pin, neg_mul, mul_neg, neg_inj, eq_comm, ← mul_inv_eq_iff_eq_mul]
  rw [← Units.val_inj]
  rfl

lemma orth_torus (z : ℂˣ) : sign * twist 2 ℂ (torus z) = torus z * sign := by
  rw [orth_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, torus_val, TwistedTwo.diag, Matrix.mul_apply, Fin.sum_univ_two]

lemma orth_reflection : sign * twist 2 ℂ reflection = reflection * sign := by
  rw [orth_iff, ← Units.val_mul, reflection_sq, Units.val_one, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma orth_cases (g : ComplexGL 2) (h : sign * twist 2 ℂ g = g * sign) :
    (∃ z, torus z = g) ∨ ∃ z, torus z * reflection = g := by
  rw [orth_iff] at h
  have he (i j : Fin 2) := congrFun (congrFun h i) j
  have h00 := he 0 0
  have h11 := he 1 1
  have h01 := he 0 1
  simp [reflection, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  have hab : g.val 0 0 * g.val 0 1 = 0 := by linear_combination h00 / 2
  have hcd : g.val 1 0 * g.val 1 1 = 0 := by linear_combination h11 / 2
  rcases mul_eq_zero.mp hab with ha | hb
  · have hbc : g.val 0 1 * g.val 1 0 = 1 := by simpa [ha] using h01
    have hd := (mul_eq_zero.mp hcd).resolve_left (right_ne_zero_of_mul_eq_one hbc)
    refine Or.inr ⟨Units.mkOfMulEqOne _ _ hbc, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection, torus_val, TwistedTwo.diag, Matrix.mul_apply, Fin.sum_univ_two, ha, hd]
    exact inv_eq_of_mul_eq_one_right hbc
  · have had : g.val 0 0 * g.val 1 1 = 1 := by simpa [hb] using h01
    have hc := (mul_eq_zero.mp hcd).resolve_right (right_ne_zero_of_mul_eq_one had)
    refine Or.inl ⟨Units.mkOfMulEqOne _ _ had, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torus_val, TwistedTwo.diag, hb, hc]
    exact inv_eq_of_mul_eq_one_right had

variable {W : Type*} [Group W] [TopologicalSpace W] (R : SimpleTwist W 2)

abbrev d := graph R.θ
abbrev T := (d R).comp torus
abbrev s := d R sign * swap 2

lemma d_inj : Function.Injective (d R) := graph_injective _
lemma d_cont : Continuous (d R) := continuous_graph R.continuous

lemma upper_entry (i j : Fin 2) (x : ComplexGL 2) :
    (d R x).val (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = x.val i j := by
  change blocks x.val 0 0 (R.θ x).val _ _ = _
  simp [blocks, reindex_apply]

def test (x : ComplexGL (2+2)) : ℂ :=
  x.val (finSumFinEquiv (.inl (0 : Fin 2))) (finSumFinEquiv (.inl (0 : Fin 2))) *
    x.val (finSumFinEquiv (.inl (1 : Fin 2))) (finSumFinEquiv (.inl (1 : Fin 2)))

lemma test_cont : Continuous test :=
  (Units.continuous_val.matrix_elem _ _).mul (Units.continuous_val.matrix_elem _ _)

lemma test_diag (z : ℂˣ) : test (d R (torus z)) = 1 := by
  rw [test, upper_entry, upper_entry]
  exact z.mul_inv

lemma test_off (z : ℂˣ) : test (d R (torus z * reflection)) = 0 := by
  rw [test, upper_entry, upper_entry]
  simp [reflection, torus_val, TwistedTwo.diag, Matrix.mul_apply, Fin.sum_univ_two]

variable (hbase : R.base = ⊤) (hp : ∀ g, R.θ g = twist 2 ℂ g)

include hbase in
lemma ambient (g : ComplexGL (2+2)) (w : W) : (g,w) ∈ R.L.group ↔ ∃ x, d R x = g := by
  let L : Endoscopy.Generic.MatrixLGroup W := ⟨2, R.base, R.connected⟩
  apply (mem_extension L R.θ g w).trans
  change (∃ x, (x,w) ∈ R.base ∧ d R x = g) ↔ _
  simp [hbase]

include hp in
lemma commute (g : ComplexGL 2) : s R * d R g = d R g * s R ↔
    sign * twist 2 ℂ g = g * sign := by
  have h : swap 2 * d R g = d R (twist 2 ℂ g) * swap 2 := by
    rw [← hp, ← mul_inv_eq_iff_eq_mul]
    exact graph_conj R.involutive g
  rw [s, mul_assoc, h, ← mul_assoc, ← mul_assoc, mul_left_inj, ← map_mul, ← map_mul,
    (d_inj R).eq_iff]

include hbase hp in
lemma diag_iff (g : ComplexGL (2+2)) (w : W) (hg : (g,w) ∈ R.L.group) :
    g ∈ (T R).range ↔ s R * g = g * s R ∧ test g = 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(commute R hp _).mpr (orth_torus z), test_diag R z⟩
  obtain ⟨x,rfl⟩ := (ambient R hbase _ _).mp hg
  rintro ⟨hx, ht⟩
  rcases orth_cases _ ((commute R hp _).mp hx) with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact ⟨z,rfl⟩
  · exact (zero_ne_one ((test_off R z).symm.trans ht)).elim

include hbase hp in
lemma component : connectedComponentIn {g : ComplexGL (2+2) | g ∈ R.L.dual ∧ s R * g = g * s R} 1 =
    ((T R).range : Set (ComplexGL (2+2))) := by
  let C := {g : ComplexGL (2+2) | g ∈ R.L.dual ∧ s R * g = g * s R}
  have h1 : (1 : ComplexGL (2+2)) ∈ C := ⟨R.L.dual.one_mem, by simp⟩
  have hone : test 1 = 1 := by simpa using test_diag R 1
  apply Set.Subset.antisymm
  · have hsub : connectedComponentIn C 1 ⊆ {g | 0 < (test g).re - 1/2} := by
      have hcont : Continuous (fun g => (test g).re - 1/2) :=
        (Complex.continuous_re.comp test_cont).sub continuous_const
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_lt (continuous_const (y := (0 : ℝ))) hcont)
        (isOpen_lt hcont (continuous_const (y := (0 : ℝ)))) ?_ ?_ ?_
      · exact Set.disjoint_left.mpr fun g (h : 0 < (test g).re - 1/2) (h' : (test g).re - 1/2 < 0) => lt_asymm h h'
      · intro g hg
        obtain ⟨hm,hc⟩ := connectedComponentIn_subset _ _ hg
        obtain ⟨x,rfl⟩ := (ambient R hbase g 1).mp hm
        rcases orth_cases _ ((commute R hp _).mp hc) with ⟨z,rfl⟩ | ⟨z,rfl⟩
        · left; simp only [Set.mem_ofPred_eq]; rw [test_diag]; norm_num
        · right; simp only [Set.mem_ofPred_eq]; rw [test_off]; norm_num
      · exact ⟨1, mem_connectedComponentIn h1, by change 0 < (test 1).re - 1/2; rw [hone]; norm_num⟩
    intro g hg
    obtain ⟨hm,hc⟩ := connectedComponentIn_subset _ _ hg
    obtain ⟨x,rfl⟩ := (ambient R hbase g 1).mp hm
    rcases orth_cases _ ((commute R hp _).mp hc) with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact ⟨z,rfl⟩
    · have h : 0 < (test (d R (torus z * reflection))).re - 1/2 := hsub hg
      rw [test_off] at h
      norm_num at h
  · have hc : IsConnected ((T R).range : Set (ComplexGL (2+2))) :=
      isConnected_range ((d_cont R).comp continuous_torus)
    apply hc.isPreconnected.subset_connectedComponentIn (T R).range.one_mem
    rintro _ ⟨z,rfl⟩
    exact ⟨(ambient R hbase _ 1).mpr ⟨torus z,rfl⟩, (commute R hp _).mpr (orth_torus z)⟩

lemma sign_twist : sign * twist 2 ℂ sign = -1 := by
  rw [twist_apply, ← mul_assoc, ← mul_assoc, sign_pin, mul_inv_eq_iff_eq_mul,
    show transposeInv 2 ℂ sign = sign by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, sign, signedAntidiagonalUnit, signedAntidiagonal, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.rev]

include hp in
lemma semisimple : Module.End.IsSemisimple (Matrix.toLin' (s R).val) := by
  have h2 : s R * s R = d R (-1) := by
    have h := graph_conj R.involutive sign
    rw [swap_inv, hp] at h
    rw [← sign_twist, map_mul, s, mul_assoc, ← mul_assoc (swap 2)]
    exact congrArg (fun x => d R sign * x) h
  have h4 : ((s R).val)^4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq, sq, ← Units.val_mul, h2, ← Units.val_mul,
      ← map_mul, neg_mul_neg, one_mul, map_one, Units.val_one]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by norm_num : ((4 : ℕ) : ℂ) ≠ 0)
      one_ne_zero).squarefree
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    ← Matrix.toLin'_pow, h4, Matrix.toLin'_one]
  exact sub_self _

variable (U : Subgroup W) (hu : U.index = 2)

/-- The splitting over the quadratic quotient. -/
def sectionGL : W →* ComplexGL 2 where
  toFun w := if w ∈ U then 1 else reflection
  map_one' := by simp
  map_mul' x y := by
    have h := Subgroup.mul_mem_iff_of_index_two hu (a := x) (b := y)
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy] at h ⊢ <;>
      simp [h, reflection_sq]

abbrev lift := (d R).comp (sectionGL U hu)

lemma lift_conj (w : W) (z : ℂˣ) :
    ∃ t, lift R U hu w * T R z * (lift R U hu w)⁻¹ = T R t := by
  change ∃ t, d R (if w ∈ U then 1 else reflection) * d R (torus z) * _ = d R (torus t)
  by_cases hw : w ∈ U
  · exact ⟨z, by simp [lift, sectionGL, hw]⟩
  · refine ⟨z⁻¹, ?_⟩
    rw [mul_inv_eq_iff_eq_mul, ite_eq_right hw, ← map_mul, reflect_torus]
    change _ = d R (torus z⁻¹) * d R (if w ∈ U then 1 else reflection)
    rw [ite_eq_right hw, map_mul]

def H : Subgroup (ComplexGL (2+2) × W) where
  carrier := {x | x.1 * (lift R U hu x.2)⁻¹ ∈ (T R).range}
  one_mem' := by simp; exact ⟨1,by simp⟩
  mul_mem' := by
    rintro ⟨g,w⟩ ⟨h,v⟩ ⟨z,hz⟩ ⟨t,ht⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at hz ht ⊢
    obtain ⟨r,hr⟩ := lift_conj R U hu w t
    refine ⟨z*r, ?_⟩
    rw [map_mul, ← hr, ht, hz]
    group
  inv_mem' := by
    rintro ⟨g,w⟩ ⟨z,hz⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv] at hz ⊢
    obtain ⟨t,ht⟩ := lift_conj R U hu w⁻¹ z⁻¹
    refine ⟨t, ?_⟩
    rw [← ht, map_inv, map_inv, hz]
    group

lemma mem_H (g : ComplexGL (2+2)) (w : W) : (g,w) ∈ H R U hu ↔
    ∃ z, d R (torus z * (if w ∈ U then 1 else reflection)) = g := by
  change (∃ z, T R z = g * (lift R U hu w)⁻¹) ↔ _
  exact exists_congr fun z => by rw [eq_mul_inv_iff_mul_eq, map_mul]; rfl

section Construction

variable [IsTopologicalGroup W] (ho : IsOpen (U : Set W))

include ho in
lemma lift_cont : Continuous (lift R U hu) := by
  refine (d_cont R).comp (f := sectionGL U hu) ?_
  have hc : IsClopen (U : Set W) := ⟨U.isClosed_of_isOpen ho,ho⟩
  change Continuous fun w => if w ∈ U then (1 : ComplexGL 2) else reflection
  refine continuous_if (fun a ha => ?_) continuousOn_const continuousOn_const
  have hf : frontier {x | x ∈ U} = ∅ := hc.frontier_eq
  rw [hf] at ha
  exact absurd ha (Set.notMem_empty a)

include hbase hp ho in
lemma closed_H : IsClosed {x : R.L.group | x.val ∈ H R U hu} := by
  let f (x : R.L.group) : ComplexGL (2+2) := (show ComplexGL (2+2) from x.val.1) * (lift R U hu x.val.2)⁻¹
  have hf : Continuous f := by
    have hfst₀ : Continuous (fun x : R.L.group => x.val.1) := continuous_subtype_val.fst
    have hfst : Continuous (fun x : R.L.group => (show ComplexGL (2+2) from x.val.1)) := hfst₀
    exact hfst.mul ((lift_cont R U hu ho).comp continuous_subtype_val.snd).inv
  have hm (x : R.L.group) : (f x, x.val.2) ∈ R.L.group := by
    have h := (ambient R hbase x.val.1 x.val.2).mp x.property
    obtain ⟨a,ha⟩ := h
    apply (ambient R hbase _ _).mpr
    exact ⟨a * (sectionGL U hu x.val.2)⁻¹, by rw [map_mul, map_inv, ha]; rfl⟩
  change IsClosed {x : R.L.group | f x ∈ (T R).range}
  simp_rw [fun x => diag_iff R hbase hp (f x) _ (hm x)]
  exact (isClosed_eq (continuous_const.mul hf) (hf.mul continuous_const)).inter
    (isClosed_eq (test_cont.comp hf) continuous_const)

include hbase hp hu ho in
lemma exists_datum : ∃ D : EndoscopicDatum R.L 1, Represents U R D := by
  refine ⟨{ group := H R U hu
            le := ?_
            isClosed := closed_H R hbase hp U hu ho
            s := s R
            s_mem := ?_
            semisimple := semisimple R hp
            dual_eq := ?_
            split := ?_
            cocycle := 1
            isCocycle := SL2EllipticTorus.isCocycle_one _
            cohomologous := SL2EllipticTorus.cohomologous_one _
            conj := ?_ }, rfl, rfl, mem_H R U hu⟩
  · rintro ⟨g,w⟩ hg
    obtain ⟨z,rfl⟩ := (mem_H R U hu g w).mp hg
    exact (ambient R hbase _ _).mpr ⟨_,rfl⟩
  · change d R sign * swap 2 * (swap 2)⁻¹ ∈ R.L.dual
    rw [mul_inv_cancel_right]
    exact (ambient R hbase _ 1).mpr ⟨_,rfl⟩
  · change {g : ComplexGL (2+2) | g * (lift R U hu 1)⁻¹ ∈ (T R).range} = _
    simp only [map_one, inv_one, mul_one]
    exact (component R hbase hp).symm
  · refine ⟨(lift R U hu).prod (MonoidHom.id W), (lift_cont R U hu ho).prodMk continuous_id,
      fun w => ⟨?_, rfl⟩⟩
    change lift R U hu w * (lift R U hu w)⁻¹ ∈ (T R).range
    rw [mul_inv_cancel]
    exact (T R).range.one_mem
  · rintro ⟨g,w⟩ hg
    obtain ⟨z,rfl⟩ := (mem_H R U hu g w).mp hg
    have h : s R * d R (torus z * (if w ∈ U then 1 else reflection)) =
        d R (torus z * (if w ∈ U then 1 else reflection)) * s R := by
      split
      · rw [mul_one]; exact (commute R hp _).mpr (orth_torus z)
      · rw [map_mul, ← mul_assoc, (commute R hp _).mpr (orth_torus z), mul_assoc,
          (commute R hp _).mpr orth_reflection, mul_assoc]
    apply Prod.ext
    · exact (mul_inv_eq_iff_eq_mul.mpr h).trans (one_mul _).symm
    · simp

end Construction

variable (D : EndoscopicDatum R.L 1) (rep : Represents U R D)

include rep in
lemma dual_iff (g : ComplexGL (2+2)) : g ∈ D.dual ↔ ∃ z, d R (torus z) = g := by
  change (g,1) ∈ D.group ↔ _
  apply (rep.2.2 g 1).trans
  simp only [U.one_mem, ite_true, mul_one]

include rep in
lemma dual_comm {x y : ComplexGL (2+2)} (hx : x ∈ D.dual) (hy : y ∈ D.dual) : x * y = y * x := by
  obtain ⟨z,rfl⟩ := (dual_iff R U D rep _).mp hx
  obtain ⟨t,rfl⟩ := (dual_iff R U D rep _).mp hy
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm z t]

include rep in
lemma centre_eq : centreH D = D.dual := by
  apply le_antisymm inf_le_left
  exact fun x hx => ⟨hx, Subgroup.mem_centralizer_iff.mpr fun _ hy => dual_comm R U D rep hy hx⟩

lemma torus_neg : torus (-1) = -1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus_val, TwistedTwo.diag]

include hbase in
lemma neg_fixed : d R (-1) ∈ fixedG R.L := by
  refine ⟨(ambient R hbase _ 1).mpr ⟨_,rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro ⟨g,w⟩ hg
  obtain ⟨x,rfl⟩ := (ambient R hbase _ _).mp hg
  apply Prod.ext
  · change d R x * d R (-1) = d R (-1) * d R x
    rw [← map_mul, ← map_mul, mul_neg_one, neg_one_mul]
  · change w * 1 = 1 * w
    rw [one_mul, mul_one]

include rep hu hbase in
lemma fixed_iff (g : ComplexGL (2+2)) : g ∈ fixedH D ↔ g = 1 ∨ g = d R (-1) := by
  constructor
  · rintro ⟨hg,h⟩
    obtain ⟨z,rfl⟩ := (dual_iff R U D rep _).mp hg
    obtain ⟨w,hw⟩ : ∃ w, w ∉ U := by
      by_contra! htop
      have he : U = ⊤ := top_unique fun w _ => htop w
      simp [he] at hu
    have hr : (d R reflection,w) ∈ D.group :=
      (rep.2.2 _ w).mpr ⟨1,by simp [hw]⟩
    have hc : d R reflection * d R (torus z) = d R (torus z) * d R reflection :=
      congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp h _ hr)
    rw [← map_mul, ← map_mul, (d_inj R).eq_iff, reflect_torus, mul_left_inj, torus_inj.eq_iff] at hc
    have hsq : (z : ℂ)^2 = 1 := by
      have hz : z * z = 1 := by nth_rw 1 [← hc]; exact inv_mul_cancel _
      rw [sq, ← Units.val_mul, hz, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left; rw [show z = 1 from Units.ext h1, map_one, map_one]
    · right; rw [show z = -1 from Units.ext h1, torus_neg]
  · rintro (rfl | rfl)
    · exact (fixedH D).one_mem
    refine ⟨(dual_iff R U D rep _).mpr ⟨-1, by rw [torus_neg]⟩,
      Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
    exact Subgroup.mem_centralizer_iff.mp (neg_fixed R hbase).2 x (D.le hx)

include rep hu hbase in
lemma fixed_le : fixedH D ≤ fixedG R.L := by
  intro g hg
  rcases (fixed_iff R hbase U hu D rep g).mp hg with rfl | rfl
  · exact (fixedG R.L).one_mem
  · exact neg_fixed R hbase

include rep hu hbase in
lemma elliptic : D.IsElliptic := by
  intro g hg
  obtain ⟨hd,hc⟩ := connectedComponentIn_subset _ _ hg
  have hm : g ∈ fixedH D :=
    ⟨hd,Subgroup.mem_centralizer_iff.mpr fun x hx => (hc x hx).symm⟩
  have h := fixed_le R hbase U hu D rep hm
  refine ⟨h.1, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp h.2 (x,1) hx)

lemma reflection_inv : reflection⁻¹ = reflection := rfl

include rep in
lemma refl_normalizes (x : ComplexGL (2+2) × W) (hx : x ∈ D.group) :
    (d R reflection, (1 : W)) * x * (d R reflection, (1 : W))⁻¹ ∈ D.group := by
  obtain ⟨g,w⟩ := x
  obtain ⟨z,rfl⟩ := (rep.2.2 _ _).mp hx
  simp only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul, mul_one]
  apply (rep.2.2 _ w).mpr
  refine ⟨z⁻¹,?_⟩
  change d R _ = d R reflection * d R _ * (d R reflection)⁻¹
  rw [← map_inv, ← map_mul, ← map_mul, reflection_inv, ← mul_assoc, reflect_torus]
  split <;> simp [mul_assoc, reflection_sq]

include rep hbase hp in
lemma refl_aut : d R reflection ∈ D.aut := by
  refine ⟨(ambient R hbase _ 1).mpr ⟨_,rfl⟩, Subgroup.conjAct_pointwise_smul_eq_self ?_,
    1, (center R.L.toMatrixLGroup).one_mem, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro x
    change ComplexGL (2+2) × W at x
    refine ⟨refl_normalizes R U D rep x,fun h => ?_⟩
    let a := (d R reflection, (1 : W))
    have ha : a * a = 1 := by
      apply Prod.ext
      · change d R reflection * d R reflection = 1
        rw [← map_mul,reflection_sq,map_one]
      · exact one_mul _
    have h' := refl_normalizes R U D rep _ h
    change a * (a * x * a⁻¹) * a⁻¹ ∈ D.group at h'
    rwa [← mul_assoc, ← mul_assoc, ha, one_mul, mul_assoc, ← _root_.mul_inv_rev, ha, inv_one, mul_one] at h'
  · rw [one_mul, rep.1]
    change d R reflection * s R * (d R reflection)⁻¹ = s R
    rw [mul_inv_eq_iff_eq_mul]
    exact ((commute R hp _).mpr orth_reflection).symm

/-- One regular element suffices to distinguish the two actions. -/
def sample : ℂˣ := Units.mk0 2 (by norm_num)

lemma sample_ne : (sample : ℂ) ≠ ↑(sample⁻¹) := by
  norm_num [sample]

lemma normalizer_cases (x : ComplexGL 2) (t : ℂˣ) (h : x * torus sample = torus t * x) :
    (∀ z, x * torus z = torus z * x) ∨ (∀ z, x * torus z = torus z⁻¹ * x) := by
  have he (i j : Fin 2) := congrArg (fun g : ComplexGL 2 => g.val i j) h
  have h00 := he 0 0
  have h01 := he 0 1
  have h10 := he 1 0
  have h11 := he 1 1
  simp [torus_val,TwistedTwo.diag,Matrix.mul_apply,Fin.sum_univ_two, -Units.val_inv_eq_inv_val] at h00 h01 h10 h11
  by_cases ht : sample = t
  · subst t
    have hb : x.val 0 1 = 0 := by
      by_contra hn
      exact sample_ne (mul_right_cancel₀ hn (by rw [mul_comm (↑(sample⁻¹) : ℂ)]; exact h01.symm))
    have hc : x.val 1 0 = 0 := by
      by_contra hn
      exact sample_ne (mul_right_cancel₀ hn (by rw [mul_comm (↑sample : ℂ)]; exact h10))
    left
    intro z
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torus_val,TwistedTwo.diag,Matrix.mul_apply,Fin.sum_univ_two,hb,hc,mul_comm]
  · have ha : x.val 0 0 = 0 := by
      by_contra hn
      exact ht (Units.ext (mul_right_cancel₀ hn (by rw [mul_comm (↑sample : ℂ)]; exact h00)))
    have hd : x.val 1 1 = 0 := by
      by_contra hn
      exact ht (inv_injective (Units.ext (mul_right_cancel₀ hn (by
        rw [mul_comm (↑(sample⁻¹) : ℂ)]; exact h11))))
    right
    intro z
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torus_val,TwistedTwo.diag,Matrix.mul_apply,Fin.sum_univ_two,ha,hd,mul_comm,-map_inv]

include rep in
lemma refl_not_kernel : d R reflection ∉ D.outKernel := by
  rintro ⟨_,y,hy,h⟩
  have hz : d R (torus sample) ∈ D.dual := (dual_iff R U D rep _).mpr ⟨_,rfl⟩
  have he : d R reflection * d R (torus sample) * (d R reflection)⁻¹ =
      d R (torus sample) := by
    apply (h _ hz).trans
    change (ComplexGL (2+2)) at y
    exact mul_inv_eq_iff_eq_mul.mpr (dual_comm R U D rep hy hz)
  rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, (d_inj R).eq_iff, reflect_torus,
    mul_left_inj, torus_inj.eq_iff] at he
  exact sample_ne (congrArg Units.val he.symm)

include rep hbase in
lemma two_actions (hr : d R reflection ∈ D.aut) (a : D.aut) : a.val ∈ D.outKernel ∨ (d R reflection)⁻¹ *
    (show ComplexGL (2+2) from a.val) ∈ D.outKernel := by
  obtain ⟨x,hx⟩ := (ambient R hbase a.val 1).mp a.property.1
  have hz : d R (torus sample) ∈ D.dual := (dual_iff R U D rep _).mpr ⟨_,rfl⟩
  have hm : d R x ∈ D.aut := hx.symm ▸ a.property
  have ht : d R x * d R (torus sample) * (d R x)⁻¹ ∈ D.dual :=
    EndoscopicDatum.conj_mem_dual hm hz
  obtain ⟨t,ht⟩ := (dual_iff R U D rep _).mp ht
  rw [eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul, (d_inj R).eq_iff] at ht
  rcases normalizer_cases x t ht.symm with hc|hc
  · left
    suffices h : d R x ∈ D.outKernel by exact hx ▸ h
    refine ⟨hm,1,D.dual.one_mem,?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := (dual_iff R U D rep _).mp hy
    change d R x * d R (torus z) * (d R x)⁻¹ = 1 * d R (torus z) * 1⁻¹
    rw [one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, hc]
  · right
    rw [← hx]
    refine ⟨?_,1,D.dual.one_mem,?_⟩
    · exact D.aut.mul_mem (D.aut.inv_mem hr) hm
    intro y hy
    obtain ⟨z,rfl⟩ := (dual_iff R U D rep _).mp hy
    let b := (d R reflection)⁻¹ * d R x
    change b * d R (torus z) * b⁻¹ = 1 * d R (torus z) * 1⁻¹
    unfold b
    rw [one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul, mul_assoc, ← map_mul, hc,
      map_mul, ← mul_assoc, ← map_inv, reflection_inv, ← map_mul, reflect_torus, inv_inv,
      map_mul, mul_assoc]

include rep hbase in
lemma out_order (hr : d R reflection ∈ D.aut) : Nat.card D.Out = 2 := by
  let b : D.aut := ⟨d R reflection, hr⟩
  refine Nat.card_eq_two_iff.mpr ⟨1, ↑b, ?_, Set.eq_univ_of_forall ?_⟩
  · intro h
    exact refl_not_kernel R U D rep ((QuotientGroup.eq_one_iff b).mp h.symm)
  · intro c
    induction c using QuotientGroup.induction_on with
    | _ a =>
      rcases two_actions R hbase U D rep hr a with h | h
      · exact Or.inl ((QuotientGroup.eq_one_iff a).mpr h)
      · exact Or.inr (QuotientGroup.eq.mpr (show b⁻¹ * a ∈ D.outKernel.subgroupOf D.aut from h)).symm

end Langlands.Stabilization.Coefficient.TwistedTwoDatumProof

namespace Langlands.Stabilization.Coefficient

open TwistedTwoDatumProof

/-- The nonsplit orthogonal representative, its centre and its outer action. -/
theorem twistedTwoDatum : TwistedTwoDatumStatement := by
  intro W _ _ _ U hu ho R hbase hp
  refine ⟨exists_datum R hbase hp U hu ho, ?_⟩
  intro D rep
  have hr := refl_aut R hbase hp U D rep
  exact ⟨elliptic R hbase U hu D rep, centre_eq R U D rep, fixed_iff R hbase U hu D rep,
    Subgroup.relIndex_eq_one.mpr (fixed_le R hbase U hu D rep), hr, refl_not_kernel R U D rep,
    out_order R hbase U D rep hr⟩

end Langlands.Stabilization.Coefficient
