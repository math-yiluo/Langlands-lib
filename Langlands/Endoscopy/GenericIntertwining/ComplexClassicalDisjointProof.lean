import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalConnected
import Langlands.Representation.RealReductive.AbelianLeviEquivalence

/-! # The connected real points model for the complex classical Borel pair -/

noncomputable section

open Langlands.RealReductive Langlands.Analysis Langlands.Analysis.OperatorIdeals

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

section
variable (V : Type*) [AddCommGroup V] [Module ℝ V]

private def polyRing : Subring (V → ℂ) where
  carrier := {f | (fun v => (f v).re) ∈ polynomialFunctions V ∧
                   (fun v => (f v).im) ∈ polynomialFunctions V}
  zero_mem' := ⟨const_mem_polynomialFunctions 0, const_mem_polynomialFunctions 0⟩
  one_mem' := ⟨const_mem_polynomialFunctions 1, const_mem_polynomialFunctions 0⟩
  add_mem' {f g} hf hg := ⟨(polynomialFunctions V).add_mem hf.1 hg.1,
    (polynomialFunctions V).add_mem hf.2 hg.2⟩
  neg_mem' {f} hf := ⟨(polynomialFunctions V).neg_mem hf.1, (polynomialFunctions V).neg_mem hf.2⟩
  mul_mem' {f g} hf hg := by
    let S := polynomialFunctions V
    exact ⟨S.sub_mem (S.mul_mem hf.1 hg.1) (S.mul_mem hf.2 hg.2),
      S.add_mem (S.mul_mem hf.1 hg.2) (S.mul_mem hf.2 hg.1)⟩

private theorem det_poly (N : ℕ) :
    (fun X : Matrix (Fin N) (Fin N) ℂ => X.det - 1) ∈
      polyRing (Matrix (Fin N) (Fin N) ℂ) := by
  let V := Matrix (Fin N) (Fin N) ℂ
  let S := polyRing V
  let p (i j : Fin N) : V →ₗ[ℝ] ℂ :=
    { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let M : Matrix (Fin N) (Fin N) S := Matrix.of fun i j =>
    ⟨p i j, dual_mem_polynomialFunctions (Complex.reLm.comp (p i j)),
      dual_mem_polynomialFunctions (Complex.imLm.comp (p i j))⟩
  have heq : (fun X : V => X.det - 1) = ((M.det - 1 : S) : V → ℂ) := by
    funext X
    let ev := (Pi.evalRingHom (fun _ : V => ℂ) X).comp S.subtype
    change X.det - 1 = ev (M.det - 1)
    rw [map_sub, map_one, RingHom.map_det]
    rfl
  rw [heq]
  exact Subtype.property _

end

variable (b : Family) (n : ℕ)

private def cuts : Set (Mat b n ℂ → ℝ) :=
  if b = .oddSO then {fun X => (X.det - 1).re, fun X => (X.det - 1).im} else ∅

private theorem cuts_poly : cuts b n ⊆ polynomialFunctions (Mat b n ℂ) := by
  have hd : (fun X : Mat b n ℂ => (X.det - 1).re) ∈ polynomialFunctions (Mat b n ℂ) ∧
      (fun X : Mat b n ℂ => (X.det - 1).im) ∈ polynomialFunctions (Mat b n ℂ) :=
    det_poly (size b n)
  unfold cuts
  split
  · exact Set.insert_subset hd.1 (Set.singleton_subset_iff.mpr hd.2)
  · exact Set.empty_subset _

private theorem points_eq (u : GeneralLinear (size b n) ℂ) :
    u ∈ points b n ℂ ↔ u ∈ (bcComplex b n).hull ∧ ∀ p ∈ cuts b n, p u.val = 0 := by
  unfold points
  rw [Subgroup.mem_inf]
  refine and_congr Iff.rfl ?_
  unfold cuts
  split
  · rw [MonoidHom.mem_ker]
    simp only [Set.forall_mem_insert, Set.forall_mem_singleton]
    change GeneralLinear.determinant u = 1 ↔ _
    rw [Units.ext_iff]
    change u.val.det = 1 ↔ _
    rw [← sub_eq_zero, Complex.ext_iff]
    rfl
  · simp

/-- Use the actual group of points as the polynomial hull by including the determinant cut. -/
def bcFull : RealReductiveGroup (Mat b n ℂ) (points b n ℂ) where
  dagger := (bcComplex b n).dagger
  dagger_isPositive := (bcComplex b n).dagger_isPositive
  toUnits := (bcComplex b n).toUnits
  isEmbedding := (bcComplex b n).isEmbedding
  equations := (bcComplex b n).equations ∪ cuts b n
  equations_le := Set.union_subset (bcComplex b n).equations_le (cuts_poly b n)
  hull := points b n ℂ
  mem_hull u := by
    rw [points_eq, (bcComplex b n).mem_hull, Set.forall_mem_union]
  dagger_mem_hull u hu := by
    obtain ⟨g, hg⟩ := (bcComplex b n).dagger_mem_range ⟨u, hu⟩
    exact (show g.val = (bcComplex b n).dagger.units u from hg) ▸ g.property
  range_le := le_of_eq (Subgroup.range_subtype _)
  isOpen_range := by
    change IsOpen ((((points b n ℂ).subtype.range).subgroupOf (points b n ℂ) :
      Subgroup (points b n ℂ)) : Set (points b n ℂ))
    rw [Subgroup.range_subtype, Subgroup.subgroupOf_self, Subgroup.coe_top]
    exact isOpen_univ
  dagger_mem_range := (bcComplex b n).dagger_mem_range

theorem bcFull_connected : (bcFull b n).IsConnectedRealPoints := by
  let : ConnectedSpace (bcFull b n).hull := bc_connectedSpace b n
  refine ⟨Subgroup.range_subtype (points b n ℂ), ?_⟩
  intro p _ hp u hu
  exact hp ⟨u, hu⟩ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- The same Borel pair for the realization with the smaller hull. -/
def fullBorel : ParabolicPair (bcFull b n) :=
  let P := (bcBorel b n).pair
  ⟨P.splitPart, P.splitPart_le, P.dagger_eq, P.commute, P.mem_splitPart,
    P.regular, P.regular_mem, P.regular_spec⟩

private def leviCoord : (fullBorel b n).leviSubgroup →* (Index b n → ℂˣ) :=
  diagonalUnits (H := points b n ℂ) (fullBorel b n).leviSubgroup
    (fun _ hg _ _ hxy => bcBorel_levi_offDiag b n hg hxy)

private theorem levi_diag (g : (fullBorel b n).leviSubgroup) :
    g.val.val.val = Matrix.diagonal (fun i => (leviCoord b n g i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; rfl
  rw [Matrix.diagonal_apply_ne _ h]
  exact bcBorel_levi_offDiag b n g.property h

private theorem levi_comm (x y : (fullBorel b n).leviSubgroup) : x * y = y * x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change x.val.val.val * y.val.val.val = y.val.val.val * x.val.val.val
  rw [levi_diag b n x, levi_diag b n y, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem split_coord_exp (X : (fullBorel b n).splitPart) (i : Index b n) :
    (leviCoord b n ((fullBorel b n).splitPartExp X) i : ℂ) =
      Complex.exp ((X : Mat b n ℂ) i i) := by
  have hX : (X : Mat b n ℂ) = Matrix.diagonal (fun i => (X : Mat b n ℂ) i i) := by
    ext j k
    by_cases h : j = k
    · subst j; rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ h]
    exact (bcBorel_scalar b n X X.property).1 h
  change ((bcFull b n).toUnits (((fullBorel b n).splitPartExp X) : points b n ℂ)).val i i = _
  rw [ParabolicPair.coe_splitPartExp, RealReductiveGroup.coe_toUnits_exp]
  change NormedSpace.exp (X : Mat b n ℂ) i i = _
  conv_lhs => rw [hX, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp]
  rw [Complex.exp_eq_exp_ℂ]

private theorem character_on_exp (d : ComplexCharacterData) (z : ℂˣ) (x : ℂ)
    (hz : (z : ℂ) = Complex.exp x) (hx : x.im = 0) :
    (d.character z : ℂ) = Complex.exp (2 * d.exponent * x) := by
  have hr : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hx]
  rw [d.character_eq, hz, hr, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_pos x.re).ne'
  rw [div_self hn, one_zpow, one_mul, Complex.cpow_def_of_ne_zero hn,
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]

private theorem trace_scalar (c : ℂ) :
    operatorTrace (c • ContinuousLinearMap.id ℂ ℂ) = c := by
  let e := stdOrthonormalBasis ℂ ℂ
  rw [operatorTrace_eq_sum_diagonal e]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, e.orthonormal.1, one_pow, RCLike.ofReal_one, mul_one]
  simp [Module.finrank_self]

variable {n}

private def leviChar (χ : TorusCharacter n) : (fullBorel b n).leviSubgroup →* ℂ :=
  (Units.coeHom ℂ).comp ((torusProduct χ (row b)).comp (leviCoord b n))

private theorem continuous_leviChar (χ : TorusCharacter n) : Continuous (leviChar b χ) :=
  Units.continuous_val.comp ((continuous_torusProduct χ (row b)).comp
    (continuous_diagonalUnits (H := points b n ℂ) (fullBorel b n).leviSubgroup
      (fun _ hg _ _ hxy => bcBorel_levi_offDiag b n hg hxy)))

private def inducing (d : Fin n → ComplexCharacterData) :
    HilbertRepresentation (fullBorel b n).zeroLeviSubgroup :=
  HilbertRepresentation.ofCharacter (bcInducing b (dataCharacter d)) (continuous_bcInducing b _)

private theorem trace_term (d : Fin n → ComplexCharacterData) (l : (fullBorel b n).leviSubgroup) :
    Complex.exp (bcExponent b d ((fullBorel b n).splitCoord l)) *
      operatorTrace ((inducing b d).action ((fullBorel b n).zeroLeviPart l)) =
      leviChar b (dataCharacter d) l := by
  let P := fullBorel b n
  let χ := dataCharacter d
  let m := P.zeroLeviPart l
  let z : P.leviSubgroup := ⟨m, m.property.1⟩
  let X := P.splitCoord l
  have hm : operatorTrace ((inducing b d).action m) = leviChar b χ z :=
    trace_scalar (bcInducing b χ m : ℂ)
  have hX : Complex.exp (bcExponent b d X) = leviChar b χ (P.splitPartExp X) := by
    change Complex.exp (∑ i, 2 * (d i).exponent * (X : Mat b n ℂ) (row b i) (row b i)) =
      ((∏ i, χ i (leviCoord b n (P.splitPartExp X) (row b i)) : ℂˣ) : ℂ)
    rw [Complex.exp_sum, Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => (character_on_exp (d i) _ _
      (split_coord_exp b n X (row b i)) (bcBorel_splitPart_im b X _)).symm
  have hl : z * P.splitPartExp X = l := Subtype.ext (P.zeroLeviPart_mul_splitPartExp l)
  change Complex.exp (bcExponent b d X) * operatorTrace ((inducing b d).action m) = leviChar b χ l
  rw [hm, hX, mul_comm, ← map_mul, hl]

set_option maxHeartbeats 5000000 in
private theorem equivalent_levi (d d' : Fin n → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) (hd' : IsUnitary (dataCharacter d'))
    (he : (bcPrincipalSeries b d).IsEquivalent (bcPrincipalSeries b d')) :
    ∃ g : points b n ℂ, ∀ l : (fullBorel b n).leviSubgroup,
      ∃ l' : (fullBorel b n).leviSubgroup, l'.val = g * l.val * g⁻¹ ∧
        leviChar b (dataCharacter d) l = leviChar b (dataCharacter d') l' := by
  have hu (a : Fin n → ComplexCharacterData) (h : IsUnitary (dataCharacter a)) :
      (inducing b a).IsUnitary :=
    isUnitary_ofCharacter_of_norm_eq_one (bcInducing b (dataCharacter a)) (continuous_bcInducing b _)
      (fun _ => norm_torusProduct h (row b) _)
  let : FiniteDimensional ℂ (inducing b d).Space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  let : FiniteDimensional ℂ (inducing b d').Space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact (fullBorel b n).exists_levi_conjugation_of_equivalent (bcFull_connected b n)
    (levi_comm b n) (inducing b d) (inducing b d') (bcExponent b d) (bcExponent b d')
    (hu d hd) (hu d' hd') he _ _ (continuous_leviChar b _) (continuous_leviChar b _)
    (trace_term b d) (trace_term b d') (bc_zeroGroup b n)

private theorem diag_levi (t : Fin n → ℂˣ) :
    bcDiag b n t ∈ (fullBorel b n).leviSubgroup := by
  apply ((bcBorel b n).mem_levi_iff_of_scalar (bcBorel_scalar b n) _).mpr
  intro i j hij
  change Matrix.diagonal (fun x => (weight b x t : ℂ)) i j = 0
  exact Matrix.diagonal_apply_ne _ (fun h => hij (congrArg _ h))

private theorem leviChar_diag (χ : TorusCharacter n) (t : Fin n → ℂˣ)
    (l : (fullBorel b n).leviSubgroup) (hl : l.val = bcDiag b n t) :
    leviChar b χ l = ((∏ i, χ i (t i) : ℂˣ) : ℂ) := by
  change ((∏ i, χ i (leviCoord b n l (row b i)) : ℂˣ) : ℂ) = _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  apply Units.ext
  change l.val.val.val (row b i) (row b i) = _
  rw [hl]
  change Matrix.diagonal (fun x => (weight b x t : ℂ)) (row b i) (row b i) = _
  rw [Matrix.diagonal_apply_eq, weight_row_eq]

private theorem torus_perm (d d' : Fin n → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) (hd' : IsUnitary (dataCharacter d'))
    (he : (bcPrincipalSeries b d).IsEquivalent (bcPrincipalSeries b d')) :
    ∃ σ : Equiv.Perm (Index b n), ∀ t : Fin n → ℂˣ, ∃ t' : Fin n → ℂˣ,
      (∀ i, weight b (σ i) t' = weight b i t) ∧
        ∏ i, dataCharacter d i (t i) = ∏ i, dataCharacter d' i (t' i) := by
  obtain ⟨g, hg⟩ := equivalent_levi b d d' hd hd' he
  obtain ⟨σ, hσ⟩ := exists_perm_nonzero g.val
  refine ⟨σ, fun t => ?_⟩
  let l : (fullBorel b n).leviSubgroup := ⟨bcDiag b n t, diag_levi b t⟩
  obtain ⟨l', h', hχ⟩ := hg l
  have htor : l'.val ∈ torus b n ℂ := ((torusStatement ℂ b n).2.2 _).mpr
    fun i j hij => bcBorel_levi_offDiag b n l'.property hij
  obtain ⟨t', ht'⟩ := htor
  have hl' : l'.val = bcDiag b n t' := Subtype.ext (Eq.symm ht')
  refine ⟨t', fun i => ?_, Units.ext ?_⟩
  · have hm : g * bcDiag b n t = bcDiag b n t' * g := by
      rw [← hl', h', inv_mul_cancel_right]
    have hm' : g.val.val * Matrix.diagonal (fun i => (weight b i t : ℂ)) =
        Matrix.diagonal (fun i => (weight b i t' : ℂ)) * g.val.val :=
      congrArg (fun x : points b n ℂ => x.val.val) hm
    exact Units.ext (diag_intertwine g.val.val _ _ hm' (hσ i)).symm
  · rw [leviChar_diag b _ t l rfl, leviChar_diag b _ t' l' hl'] at hχ
    exact hχ

private theorem signed_coords {σ : Equiv.Perm (Index b n)}
    (hs : ∀ t : Fin n → ℂˣ, ∃ t' : Fin n → ℂˣ, ∀ i, weight b (σ i) t' = weight b i t) :
    ∃ (τ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      ∀ t t' : Fin n → ℂˣ, (∀ i, weight b (σ i) t' = weight b i t) →
        ∀ i, t' (τ i) = if ε i then (t i)⁻¹ else t i := by
  have hn : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    norm_num at h'
  have hrow (i : Fin n) : ∃ (j : Fin n) (s : Bool),
      ∀ t t' : Fin n → ℂˣ, (∀ k, weight b (σ k) t' = weight b k t) →
        t' j = if s then (t i)⁻¹ else t i := by
    rcases coord_cases b (σ (row b i)) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨hm, hm'⟩
    · refine ⟨j, false, fun t t' ht => ?_⟩
      simpa only [hj, weight_row_eq, Bool.false_eq_true, ite_false] using ht (row b i)
    · refine ⟨j, true, fun t t' ht => ?_⟩
      have he := ht (row b i)
      rw [hj, weight_rev_row, weight_row_eq] at he
      simp only [ite_true, ← he, inv_inv]
    · obtain ⟨t', ht⟩ := hs (fun _ => -1)
      have he := ht (row b i)
      rw [weight_middle b t' hm hm', weight_row_eq] at he
      exact (hn he.symm).elim
  choose f ε hf using hrow
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    let t : Fin n → ℂˣ := fun k => if k = i then -1 else 1
    obtain ⟨t', ht⟩ := hs t
    have he := hf i t t' ht
    rw [hij, hf j t t' ht] at he
    simp [t, Ne.symm hne, Ne.symm hn] at he
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ε,
    fun t t' ht i => hf i t t' ht⟩

private theorem signed_match (χ χ' : TorusCharacter n) (τ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) (hs : ∀ t : Fin n → ℂˣ, ∃ t' : Fin n → ℂˣ,
      (∀ i, t' (τ i) = if ε i then (t i)⁻¹ else t i) ∧
        ∏ i, χ i (t i) = ∏ i, χ' i (t' i)) : WeylRelated χ χ' := by
  refine ⟨τ.symm, fun i => ε (τ.symm i), fun j z => ?_⟩
  obtain ⟨i, rfl⟩ := τ.surjective j
  rw [Equiv.symm_apply_apply]
  let t : Fin n → ℂˣ := fun k => if k = i then z else 1
  obtain ⟨t', ht, hp⟩ := hs t
  have he : χ i z = χ' (τ i) (if ε i then z⁻¹ else z) := by
    rw [Finset.prod_eq_single i, Finset.prod_eq_single (τ i)] at hp
    · simpa [ht i, t] using hp
    · intro j _ hj
      obtain ⟨k, rfl⟩ := τ.surjective j
      simp [ht, t, show k ≠ i from fun e => hj (congrArg τ e)]
    · simp
    · intro k _ hk; simp [t, hk]
    · simp
  cases h : ε i <;> simp [h] at he ⊢ <;> simp [he]

/-- Equivalence of unitary normalized principal series forces the inducing characters
to differ by a signed permutation. -/
theorem bcPrincipalSeriesDisjoint (b : Family) (n : ℕ) : BCPrincipalSeriesDisjointStatement b n := by
  intro d d' hd hd' he
  obtain ⟨σ, hσ⟩ := torus_perm b d d' hd hd' he
  obtain ⟨τ, ε, hτε⟩ := signed_coords b (σ := σ) fun t => by
    obtain ⟨t', ht', _⟩ := hσ t
    exact ⟨t', ht'⟩
  apply signed_match _ _ τ ε
  intro t
  obtain ⟨t', ht', hp⟩ := hσ t
  exact ⟨t', hτε t t' ht', hp⟩

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
