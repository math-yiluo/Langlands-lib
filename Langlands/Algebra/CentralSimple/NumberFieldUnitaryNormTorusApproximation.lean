import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusAssembly
import Langlands.Global.AdelicFunctoriality.MixedWeakApproximation

/-! # Simultaneous approximation of conjugate-reciprocal polynomials -/

noncomputable section

universe u

open scoped TensorProduct
open Polynomial

namespace Langlands.CentralSimple.NormTorus

open Langlands.GroupScheme.SU3Root

section WeakApproximation

variable {F : Type u} [Field F] [NumberField F]

/-- Weak approximation at finitely many places of a number field. -/
theorem exists_algebraMap_mem_places (T : Finset (Global.Place F))
    (V : ∀ v : Global.Place F, Set (Global.placeCompletion F v))
    (hV : ∀ v ∈ T, IsOpen (V v) ∧ (V v).Nonempty) :
    ∃ x : F, ∀ v ∈ T, algebraMap F (Global.placeCompletion F v) x ∈ V v := by
  classical
  let S : Finset (Global.FinitePlace F) := T.preimage Sum.inr Sum.inr_injective.injOn
  obtain ⟨x, hxA, hxB⟩ := Global.AdelicFunctoriality.exists_algebraMap_mem_open S
    (fun p => V (Sum.inr p.1)) (fun p => (hV _ (Finset.mem_preimage.mp p.2)).1)
    (fun p => (hV _ (Finset.mem_preimage.mp p.2)).2)
    (fun w => if Sum.inl w ∈ T then V (Sum.inl w) else Set.univ)
    (fun w => by
      by_cases h : Sum.inl w ∈ T
      · simp only [h, ↓reduceIte]; exact (hV _ h).1
      · simp only [h, ↓reduceIte]; exact isOpen_univ)
    (fun w => by
      by_cases h : Sum.inl w ∈ T
      · simp only [h, ↓reduceIte]; exact (hV _ h).2
      · simp only [h, ↓reduceIte]; exact Set.univ_nonempty)
  refine ⟨x, fun v hv => ?_⟩
  rcases v with w | p
  · have := hxB w
    simp only [hv, ↓reduceIte] at this
    exact this
  · exact hxA ⟨p, Finset.mem_preimage.mpr hv⟩

/-- Weak approximation of finitely many coordinates at finitely many places. -/
theorem exists_vec_mem_places {ι : Type*} [Finite ι] (T : Finset (Global.Place F))
    (W : ∀ v : Global.Place F, Set (ι → Global.placeCompletion F v))
    (hW : ∀ v ∈ T, IsOpen (W v) ∧ (W v).Nonempty) :
    ∃ x : ι → F, ∀ v ∈ T, (fun i => algebraMap F (Global.placeCompletion F v) (x i)) ∈ W v := by
  classical
  have hbox : ∀ v ∈ T, ∃ u : ι → Set (Global.placeCompletion F v),
      (∀ i, IsOpen (u i) ∧ (u i).Nonempty) ∧ Set.univ.pi u ⊆ W v := by
    intro v hv
    obtain ⟨d, hd⟩ := (hW v hv).2
    obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.mp (hW v hv).1 d hd
    exact ⟨u, fun i => ⟨(hu i).1, d i, (hu i).2⟩, hsub⟩
  choose u hu hsub using hbox
  let V : ι → ∀ v : Global.Place F, Set (Global.placeCompletion F v) :=
    fun i v => if h : v ∈ T then u v h i else Set.univ
  have hx : ∀ i, ∃ x : F, ∀ v ∈ T, algebraMap F (Global.placeCompletion F v) x ∈ V i v := by
    intro i
    refine exists_algebraMap_mem_places T (V i) fun v hv => ?_
    simp only [V, dite_eq_left hv]
    exact hu v hv i
  choose x hx using hx
  refine ⟨x, fun v hv => hsub v hv fun i _ => ?_⟩
  have := hx i v hv
  simpa only [V, dite_eq_left hv] using this

end WeakApproximation

section Symmetrization

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- The coefficients of the symmetrization of the parameters `a`. -/
def symCoeff (z : E) (n : ℕ) (a : ℕ → E) (i : ℕ) : E :=
  if i = 0 then (-1) ^ n * z
  else algebraMap F E (1 / 2) * (a i + (-1) ^ n * z * conjugation F E (a (n - i)))

/-- The monic conjugate-reciprocal polynomial with symmetrized coefficients `a`. -/
def symPoly (z : E) (n : ℕ) (a : ℕ → E) : E[X] :=
  X ^ n + ∑ i ∈ Finset.range n, C (symCoeff (F := F) z n a i) * X ^ i

variable {z : E} {n : ℕ} (a : ℕ → E)

theorem symPoly_lower_degree :
    (∑ i ∈ Finset.range n, C (symCoeff (F := F) z n a i) * X ^ i).degree < (n : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
    (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))

theorem symPoly_monic : (symPoly (F := F) z n a).Monic :=
  monic_X_pow_add (symPoly_lower_degree (F := F) a)

theorem symPoly_natDegree : (symPoly (F := F) z n a).natDegree = n := by
  rw [symPoly, natDegree_add_eq_left_of_degree_lt
    ((symPoly_lower_degree (F := F) a).trans_eq (degree_X_pow n).symm), natDegree_X_pow]

theorem symPoly_coeff_of_lt {k : ℕ} (hk : k < n) :
    (symPoly (F := F) z n a).coeff k = symCoeff (F := F) z n a k := by
  rw [symPoly, coeff_add, coeff_X_pow, ite_eq_right hk.ne, zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hik
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hik)]
  · intro hk'
    exact absurd (Finset.mem_range.mpr hk) hk'

theorem symPoly_isConjRecip (hzc : z * conjugation F E z = 1) (hn : 0 < n) :
    IsConjRecip (F := F) z n (symPoly (F := F) z n a) := by
  intro k hk
  have hsq : ((-1 : E) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hlead : (symPoly (F := F) z n a).coeff n = 1 := by
    have h := (symPoly_monic (F := F) (z := z) (n := n) a).coeff_natDegree
    rwa [symPoly_natDegree] at h
  have hc2 : conjugation F E (algebraMap F E (1 / 2)) = algebraMap F E (1 / 2) :=
    (conjugation F E).commutes _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.sub_zero, hlead, symPoly_coeff_of_lt (F := F) a hn, symCoeff, ite_eq_left rfl, map_mul,
      conj_neg_one_pow]
    linear_combination (-1 : E) * hzc - z * conjugation F E z * hsq
  rcases eq_or_lt_of_le hk with rfl | hkn
  · rw [Nat.sub_self, hlead, map_one, mul_one, symPoly_coeff_of_lt (F := F) a hn, symCoeff,
      ite_eq_left rfl]
  · rw [symPoly_coeff_of_lt (F := F) a (by omega), symPoly_coeff_of_lt (F := F) a hkn, symCoeff,
      symCoeff, ite_eq_right (show n - k ≠ 0 by omega), ite_eq_right hk0.ne', Nat.sub_sub_self hk, map_mul, map_add, map_mul,
      map_mul, conj_neg_one_pow, conj_conj, hc2]
    linear_combination (-(algebraMap F E (1 / 2) * a (n - k)) * (z * conjugation F E z)) * hsq +
      (-(algebraMap F E (1 / 2) * a (n - k))) * hzc

end Symmetrization

section Coordinates

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  (K : Type u) [CommRing K] [Algebra F K] (b : Module.Basis (Fin 2) F E) (z : E) (n : ℕ)

/-- The coordinates of an element of `K ⊗[F] E` in the basis `1 ⊗ b j`. -/
abbrev coord (w : K ⊗[F] E) (j : Fin 2) : K := (Algebra.TensorProduct.basis K b).repr w j

/-- The matrix of `w ↦ (1 ⊗ z) * c_K(w)` in the coordinates `coord`. -/
def symMatrix (j k : Fin 2) : K := algebraMap F K (b.repr (z * conjugation F E (b j)) k)

/-- The symmetrization of coefficient coordinates. -/
def symCoords (d : Fin n → Fin 2 → K) : Fin n → Fin 2 → K := fun i k =>
  if h : (i : ℕ) = 0 then algebraMap F K (b.repr ((-1) ^ n * z) k)
  else algebraMap F K (1 / 2) * (d i k + (-1) ^ n *
    ∑ j, d ⟨n - i, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.pos_of_ne_zero h)⟩ j *
      symMatrix K b z j k)

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem coord_one_tmul (e : E) (j : Fin 2) :
    coord K b ((1 : K) ⊗ₜ[F] e) j = algebraMap F K (b.repr e j) := by
  simp [coord, Algebra.TensorProduct.basis_repr_tmul]

theorem coord_mul_conj (w : K ⊗[F] E) (k : Fin 2) :
    coord K b ((-1) ^ n * ((1 : K) ⊗ₜ[F] z) *
        Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom w) k =
      (-1) ^ n * ∑ j, coord K b w j * symMatrix K b z j k := by
  have hw := (Algebra.TensorProduct.basis K b).sum_repr w
  have hsign : (-1 : K ⊗[F] E) ^ n = algebraMap K (K ⊗[F] E) ((-1) ^ n) := by
    rw [map_pow, map_neg, map_one]
  have h1 : (-1 : K ⊗[F] E) ^ n * ((1 : K) ⊗ₜ[F] z) *
      Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom w =
      ((-1 : K) ^ n) • ∑ j, coord K b w j • ((1 : K) ⊗ₜ[F] (z * conjugation F E (b j))) := by
    conv_lhs => rw [← hw]
    rw [hsign, mul_assoc, ← Algebra.smul_def, map_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, mul_smul_comm, Algebra.TensorProduct.basis_apply,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  rw [h1, coord, map_smul, map_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  exact coord_one_tmul K b _ k

theorem coord_one_tmul_mul_conj (e : E) (k : Fin 2) :
    coord K b ((1 : K) ⊗ₜ[F] ((-1) ^ n * z * conjugation F E e)) k =
      (-1) ^ n * ∑ j, coord K b ((1 : K) ⊗ₜ[F] e) j * symMatrix K b z j k := by
  rw [← coord_mul_conj K b z n]
  refine congrArg (fun w => coord K b w k) ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change Algebra.TensorProduct.includeRight ((-1) ^ n * z * conjugation F E e) = _
  rw [map_mul, map_mul, map_pow, map_neg, map_one]
  rfl

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem neg_one_pow_mul_one_tmul :
    (-1 : K ⊗[F] E) ^ n * ((1 : K) ⊗ₜ[F] z) = (1 : K) ⊗ₜ[F] ((-1) ^ n * z) := by
  change _ = Algebra.TensorProduct.includeRight ((-1) ^ n * z)
  rw [map_mul, map_pow, map_neg, map_one]
  rfl

/-- A local conjugate-reciprocal polynomial is fixed by the symmetrization of coordinates. -/
theorem symCoords_of_conjRecip [CharZero F] (f : (K ⊗[F] E)[X]) (hm : f.Monic)
    (hd : f.natDegree = n)
    (hf : ∀ i ≤ n, f.coeff (n - i) = (-1) ^ n * ((1 : K) ⊗ₜ[F] z) *
      Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom (f.coeff i)) :
    symCoords K b z n (fun (i : Fin n) (j : Fin 2) => coord K b (f.coeff i) j) =
      fun (i : Fin n) (j : Fin 2) => coord K b (f.coeff i) j := by
  funext i k
  have hi := i.isLt
  unfold symCoords
  by_cases h : (i : ℕ) = 0
  · rw [dite_eq_left h]
    have h0 := hf n le_rfl
    have hn1 : f.coeff n = 1 := hd ▸ hm.coeff_natDegree
    rw [Nat.sub_self, hn1, map_one, mul_one, neg_one_pow_mul_one_tmul] at h0
    rw [h, h0, coord_one_tmul]
  · rw [dite_eq_right h]
    have hrel := hf (n - i) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hi.le] at hrel
    have hc : coord K b (f.coeff i) k =
        (-1) ^ n * ∑ j, coord K b (f.coeff (n - i)) j * symMatrix K b z j k := by
      rw [hrel]
      exact coord_mul_conj K b z n _ k
    change algebraMap F K (1 / 2) * (coord K b (f.coeff i) k +
      (-1) ^ n * ∑ j, coord K b (f.coeff (n - i)) j * symMatrix K b z j k) = _
    rw [← hc, ← two_mul, ← mul_assoc, ← map_ofNat (algebraMap F K) 2, ← map_mul, one_div,
      inv_mul_cancel₀ (two_ne_zero), map_one, one_mul]

/-- Parameters in `E` from coordinates in `F`. -/
def symParam (x : Fin n → Fin 2 → F) (m : ℕ) : E :=
  if h : m < n then b.equivFun.symm (x ⟨m, h⟩) else 0

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem coord_one_tmul_symParam (x : Fin n → Fin 2 → F) {m : ℕ} (hm : m < n) (j : Fin 2) :
    coord K b ((1 : K) ⊗ₜ[F] symParam b n x m) j = algebraMap F K (x ⟨m, hm⟩ j) := by
  rw [coord_one_tmul, symParam, dite_eq_left hm, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- The coordinates of the symmetrized polynomial are the symmetrized coordinates. -/
theorem coord_symPoly (x : Fin n → Fin 2 → F) :
    (fun (i : Fin n) (j : Fin 2) =>
      coord K b ((1 : K) ⊗ₜ[F] (symPoly (F := F) z n (symParam b n x)).coeff i) j) =
      symCoords K b z n (fun i j => algebraMap F K (x i j)) := by
  funext i k
  have hi := i.isLt
  rw [symPoly_coeff_of_lt (F := F) _ hi]
  unfold symCoeff symCoords
  by_cases h : (i : ℕ) = 0
  · rw [ite_eq_left h, dite_eq_left h, coord_one_tmul]
  · rw [ite_eq_right h, dite_eq_right h]
    have hlt : n - i < n := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero h)
    have hsplit : (1 : K) ⊗ₜ[F] (algebraMap F E (1 / 2) * (symParam b n x i +
        (-1) ^ n * z * conjugation F E (symParam b n x (n - i)))) =
        algebraMap F K (1 / 2) • ((1 : K) ⊗ₜ[F] symParam b n x i +
          (1 : K) ⊗ₜ[F] ((-1) ^ n * z * conjugation F E (symParam b n x (n - i)))) := by
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.tmul_add, algebraMap_smul]
    rw [hsplit, coord, map_smul, Finsupp.smul_apply, smul_eq_mul, map_add, Finsupp.add_apply,
      ← coord, ← coord, coord_one_tmul_mul_conj, coord_one_tmul_symParam K b n x hi]
    simp only [coord_one_tmul_symParam K b n x hlt]

theorem continuous_symCoords [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (symCoords K b z n) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  by_cases h : (i : ℕ) = 0
  · simp only [symCoords, dite_eq_left h]
    exact continuous_const
  · simp only [symCoords, dite_eq_right h]
    fun_prop

end Coordinates

section Approximation

variable {F E : Type u} [Field F] [NumberField F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- Simultaneous approximation: open coordinate conditions at finitely many places, each
containing the coordinates of a local conjugate-reciprocal polynomial, are met by one global
conjugate-reciprocal polynomial. -/
theorem exists_conjRecip_of_local (z : E) (hzc : z * conjugation F E z = 1) (n : ℕ)
    (hn : 0 < n) (b : Module.Basis (Fin 2) F E) (T : Finset (Global.Place F))
    (Q : Global.Place F → E[X] → Prop)
    (hQ : ∀ v ∈ T, ∃ (f : (Global.placeCompletion F v ⊗[F] E)[X])
      (U : Set (Fin n → Fin 2 → Global.placeCompletion F v)),
      f.Monic ∧ f.natDegree = n ∧
      (∀ i ≤ n, f.coeff (n - i) = (-1) ^ n * ((1 : Global.placeCompletion F v) ⊗ₜ[F] z) *
        Algebra.TensorProduct.map
          (AlgHom.id (Global.placeCompletion F v) (Global.placeCompletion F v))
          (conjugation F E).toAlgHom (f.coeff i)) ∧
      IsOpen U ∧
      (fun (i : Fin n) (j : Fin 2) =>
        (Algebra.TensorProduct.basis (Global.placeCompletion F v) b).repr (f.coeff i) j) ∈ U ∧
      ∀ g : E[X], g.Monic → g.natDegree = n → IsConjRecip (F := F) z n g →
        (fun (i : Fin n) (j : Fin 2) =>
          (Algebra.TensorProduct.basis (Global.placeCompletion F v) b).repr
            ((1 : Global.placeCompletion F v) ⊗ₜ[F] g.coeff i) j) ∈ U → Q v g) :
    ∃ g : E[X], g.Monic ∧ g.natDegree = n ∧ IsConjRecip (F := F) z n g ∧ ∀ v ∈ T, Q v g := by
  classical
  choose f U hfm hfd hfr hUo hfU hQU using hQ
  let W : ∀ v : Global.Place F, Set (Fin n × Fin 2 → Global.placeCompletion F v) :=
    fun v => if hv : v ∈ T then
      {d | symCoords (Global.placeCompletion F v) b z n (fun i j => d (i, j)) ∈ U v hv}
    else Set.univ
  have hW : ∀ v ∈ T, IsOpen (W v) ∧ (W v).Nonempty := by
    intro v hv
    simp only [W, dite_eq_left hv]
    refine ⟨(hUo v hv).preimage ((continuous_symCoords _ b z n).comp ?_),
      ⟨fun ij => coord _ b ((f v hv).coeff ij.1) ij.2, ?_⟩⟩
    · exact continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
    · change symCoords _ b z n
        (fun (i : Fin n) (j : Fin 2) => coord _ b ((f v hv).coeff i) j) ∈ U v hv
      rw [symCoords_of_conjRecip _ b z n (f v hv) (hfm v hv) (hfd v hv) (hfr v hv)]
      exact hfU v hv
  obtain ⟨x, hx⟩ := exists_vec_mem_places T W hW
  let a : ℕ → E := symParam b n (fun i j => x (i, j))
  refine ⟨symPoly (F := F) z n a, symPoly_monic (F := F) a, symPoly_natDegree (F := F) a,
    symPoly_isConjRecip (F := F) a hzc hn, fun v hv => ?_⟩
  refine hQU v hv _ (symPoly_monic (F := F) a) (symPoly_natDegree (F := F) a)
    (symPoly_isConjRecip (F := F) a hzc hn) ?_
  have hxv := hx v hv
  simp only [W, dite_eq_left hv, Set.mem_ofPred_eq] at hxv
  change (fun (i : Fin n) (j : Fin 2) => coord (Global.placeCompletion F v) b
    ((1 : Global.placeCompletion F v) ⊗ₜ[F] (symPoly (F := F) z n a).coeff i) j) ∈ U v hv
  rw [coord_symPoly]
  exact hxv

end Approximation

end Langlands.CentralSimple.NormTorus
