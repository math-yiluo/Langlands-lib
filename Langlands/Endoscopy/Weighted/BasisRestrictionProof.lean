import Langlands.Endoscopy.Weighted.BasisRestriction
import Langlands.LinearAlgebra.GMFamilyGramCoordinates
import Mathlib.Data.Fintype.Perm

/-! # Signed logarithmic basis sums under restriction of roots -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm Unramified
universe u v r

namespace BasisRestriction

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω I : Type} [Fintype I]
  {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {U : Submodule ℝ E} {n : ℕ} {x : Ω → E}

private theorem range_enumerate (s : Index U n x) (p : Equiv.Perm (Fin n)) :
    Set.range (enumerate s ∘ p) = ↑s.val := by
  let e := Fintype.equivFinOfCardEq (α := ↥s.val) (n := n) (by simpa using s.prop.1)
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact (e.symm (p j)).property
  · intro hi
    refine ⟨p.symm (e ⟨i, hi⟩), ?_⟩
    change (e.symm (p (p.symm _))).val = i
    rw [p.apply_symm_apply, e.symm_apply_apply]

private theorem ordered_injective (U : Submodule ℝ E) (n : ℕ) (x : Ω → E) :
    Function.Injective (fun a : Index U n x × Equiv.Perm (Fin n) => enumerate a.1 ∘ a.2) := by
  rintro ⟨s, p⟩ ⟨t, q⟩ (h : enumerate s ∘ p = enumerate t ∘ q)
  have hs : s = t := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← range_enumerate s p, ← range_enumerate t q, h]
  subst t
  have he : Function.Injective (enumerate s) :=
    Subtype.val_injective.comp (Fintype.equivFinOfCardEq (α := ↥s.val)
      (n := n) (by simpa using s.prop.1)).symm.injective
  exact Prod.ext rfl (Equiv.ext fun j => he (congrFun h j))

private theorem exists_ordering {f : Fin n → Ω} (hi : LinearIndependent ℝ (x ∘ f))
    (hu : ∀ j, x (f j) ∈ U) :
    ∃ s : Index U n x, ∃ p : Equiv.Perm (Fin n), enumerate s ∘ p = f := by
  have hf : Function.Injective f := fun _ _ h => hi.injective (congrArg x h)
  let t := Finset.univ.image f
  have ht : t.card = n := by simp [t, Finset.card_image_of_injective _ hf]
  let g : Fin n → t := fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  let e : Fin n ≃ t := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ h => hf (congrArg Subtype.val h), by simp [ht]⟩)
  have hm : ∀ i ∈ t, x i ∈ U := by
    intro i h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact hu j
  let s : Index U n x := ⟨t, ht, hm, (linearIndependent_equiv e).mp hi⟩
  let a := Fintype.equivFinOfCardEq (α := ↥s.val) (n := n) (by simpa using s.prop.1)
  refine ⟨s, e.trans a, ?_⟩
  funext j
  change (a.symm (a (e j))).val = f j
  rw [a.symm_apply_apply]
  rfl

private theorem volume_zero {v : Fin n → E} (h : ¬ LinearIndependent ℝ v) :
    gramVolume v = 0 := not_ne_iff.mp (mt (gramVolume_ne_zero_iff _).mp h)

/-- Every independent tuple in the flat occurs once per choice of subset and ordering. -/
private theorem ordered_sum [Fintype Ω] (U : Submodule ℝ E) (x : Ω → E) (z : Ω → ℂ) (n : ℕ) :
    (∑ s : Index U n x, (gramVolume (x ∘ enumerate s) : ℂ) * ∏ j, z (enumerate s j)) =
      moment n x (fun i => if x i ∈ U then z i else 0) := by
  let w (s : Index U n x) := (gramVolume (x ∘ enumerate s) : ℂ) * ∏ j, z (enumerate s j)
  let g (f : Fin n → Ω) := (gramVolume (x ∘ f) : ℂ) * ∏ j, if x (f j) ∈ U then z (f j) else 0
  have count : (∑ a : Index U n x × Equiv.Perm (Fin n), w a.1) = ∑ f, g f := by
    apply Fintype.sum_of_injective _ (ordered_injective U n x)
    · intro f hout
      by_cases hi : LinearIndependent ℝ (x ∘ f)
      · by_cases hu : ∀ j, x (f j) ∈ U
        · obtain ⟨s, p, hp⟩ := exists_ordering hi hu
          exact (hout ⟨(s, p), hp⟩).elim
        · push Not at hu
          obtain ⟨j, hj⟩ := hu
          unfold g
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
      · simp [g, volume_zero hi]
    · rintro ⟨s, p⟩
      change w s = g (enumerate s ∘ p)
      have hm (j : Fin n) : x (enumerate s (p j)) ∈ U :=
        s.prop.2.1 _ (show (enumerate s ∘ p) j ∈ (s.val : Set Ω) by
          rw [← range_enumerate s p]
          exact Set.mem_range_self j)
      unfold w g
      rw [← Function.comp_assoc, gramVolume_reindex, ← Equiv.prod_comp p (fun j => z (enumerate s j))]
      simp only [Function.comp_apply, hm, ite_true]
  rw [Fintype.sum_prod_type] at count
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at count
  change (∑ s, w s) = (n.factorial : ℂ)⁻¹ * ∑ f, g f
  rw [← count, inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

private theorem signed_scalar {v : E} (hv : v ≠ 0) (a : ℝ) :
    |a| * Real.sign ⟪v, a • v⟫ = a := by
  rw [real_inner_smul_right]
  have hp := real_inner_self_pos.mpr hv
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hp), abs_of_neg ha, mul_neg_one, neg_neg]
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hp), abs_of_pos ha, mul_one]

private theorem signed_volume (v : Fin n → E) (hi : LinearIndependent ℝ v) (c : Fin n → ℝ) :
    gramVolume (fun j => c j • v j) * (∏ j, Real.sign ⟪v j, c j • v j⟫) =
      gramVolume v * ∏ j, c j := by
  have hvol := gramVolume_transform v (Matrix.diagonal c)
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.det_diagonal, Finset.abs_prod] at hvol
  rw [hvol, mul_comm _ (gramVolume v), mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (gramVolume v * ·) (Finset.prod_congr rfl fun j _ => signed_scalar (hi.ne_zero j) _)

private theorem basis_term (s : Index U n x) (χ : Ω → I → ℤ) (c : Ω → ℝ) (a : Torus F I) :
    ((gramVolume ((fun i => c i • x i) ∘ enumerate s) *
      ∏ j, Real.sign ⟪x (enumerate s j), c (enumerate s j) • x (enumerate s j)⟫ : ℝ) : ℂ) *
      monomial (χ ∘ enumerate s) a =
      (gramVolume (x ∘ enumerate s) : ℂ) * ∏ j, weight χ c a (enumerate s j) := by
  let e := Fintype.equivFinOfCardEq (α := ↥s.val) (n := n) (by simpa using s.prop.1)
  have hi : LinearIndependent ℝ (x ∘ enumerate s) := s.prop.2.2.comp e.symm e.symm.injective
  have hv := signed_volume (x ∘ enumerate s) hi (c ∘ enumerate s)
  simp only [Function.comp_def] at hv ⊢
  rw [hv, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]
  simp [weight, monomial, Finset.prod_mul_distrib]

/-- The factorial in the moment cancels the multiplicity of the orderings. -/
theorem signedBasis : SignedBasisStatement.{v,r} := by
  intro E _ _ _ Ω I _ _ U x c χ S h F _ _ _ _ a
  rw [onFlat, ← ordered_sum, BasisSum.value, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => basis_term s χ c a

/-- Within a fiber of tuples the volume is constant and the weights sum independently. -/
theorem groupMoment : GroupStatement.{v} := by
  intro E _ _ Ω Ω' _ _ q n y z
  unfold moment
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (fun f : Fin n → Ω => q ∘ f)]
  apply Finset.sum_congr rfl
  intro g _
  let t (j : Fin n) := Finset.univ.filter (fun i => q i = g j)
  have hf : Finset.univ.filter (fun f : Fin n → Ω => q ∘ f = g) = Fintype.piFinset t := by
    ext f
    simp [Fintype.mem_piFinset, t, funext_iff]
  rw [Finset.prod_univ_sum t (fun _ i => z i), Finset.mul_sum, ← hf]
  apply Finset.sum_congr rfl
  intro f h
  rw [Function.comp_assoc, (Finset.mem_filter.mp h).2]

variable [FiniteDimensional ℝ E] {ι : Type u} [SemilatticeSup ι] [OrderBot ι]
  (D : LeviSpaces ι E) {L R B : ι}

private theorem relative_injective : Function.Injective D.relative := by
  have recover (A : ι) : (D.relative A)ᗮ ⊓ D.flat ⊥ = D.flat A := by
    rw [LeviSpaces.relative, inf_comm (D.flat ⊥)]
    exact Submodule.orthogonal_inf_orthogonal_inf_of_le (D.antitone bot_le)
  intro A B h
  apply D.injective
  rw [← recover A, ← recover B, h]

private theorem dim_of_contributing (h : D.d R L B ≠ 0) :
    finrank ℝ (D.relative B) = degree D L R := by
  obtain ⟨_, _, hd, hs⟩ := (D.d_ne_zero_iff R L B).mp h
  have he := Submodule.finrank_sup_add_finrank_inf_eq (D.relative L) (D.relative B)
  rw [hs, hd.eq_bot, finrank_bot, add_zero] at he
  rw [degree, he, Nat.add_sub_cancel_left]

/-- The dimension condition alone suffices, including when projection is singular. -/
private theorem projected_volume (U V : Submodule ℝ E) (v : Fin n → E)
    (hi : LinearIndependent ℝ v) (hd : finrank ℝ U + n = finrank ℝ V) :
    measureFactor U (Submodule.span ℝ (Set.range v)) V * gramVolume v =
      gramVolume (fun j => Uᗮ.starProjection (v j)) := by
  let b := stdOrthonormalBasis ℝ U
  have hb : gramVolume b.toBasis = 1 := by
    rw [gramVolume_eq_abs_det_toMatrix' b, Basis.toMatrix_self, Matrix.det_one, abs_one]
  have h := gramVolume_sum_eq_measureFactor (V := V) b.toBasis (Basis.span hi)
    (by rw [finrank_span_eq_card hi, Fintype.card_fin, hd])
  rw [hb, mul_one, ← gramVolume_subtype _ (Basis.span hi)] at h
  simp only [Basis.span_apply, OrthonormalBasis.coe_toBasis] at h
  exact h.symm.trans (gramVolume_join_orthogonalProjection U b v)

private theorem projection_term [Fintype ι] (hl : L ≤ R) (v : Fin (degree D L R) → E)
    (z : Fin (degree D L R) → ℂ) (hflat : LinearIndependent ℝ v →
      ∃ B, B ≤ R ∧ Submodule.span ℝ (Set.range v) = D.relative B) :
    (∑ A, (D.d R L A : ℂ) * ((gramVolume v : ℂ) *
      ∏ j, if v j ∈ D.relative A then z j else 0)) =
      (gramVolume (fun j => (D.relative L)ᗮ.starProjection (v j)) : ℂ) * ∏ j, z j := by
  by_cases hi : LinearIndependent ℝ v
  · obtain ⟨B, hB, hs⟩ := hflat hi
    have hm (j) : v j ∈ D.relative B := hs ▸ Submodule.subset_span (Set.mem_range_self j)
    have hd := Nat.add_sub_of_le (Submodule.finrank_mono (D.relative_mono hl))
    have hv := projected_volume (D.relative L) (D.relative R) v hi hd
    rw [hs] at hv
    rw [Finset.sum_eq_single B]
    · simp only [hm, ite_true, LeviSpaces.d, ite_eq_left (And.intro hl hB), ← mul_assoc,
        ← Complex.ofReal_mul, hv]
    · intro A _ hne
      by_cases ha : D.d R L A = 0
      · simp [ha]
      have hmiss : ¬ ∀ j, v j ∈ D.relative A := by
        intro hall
        have hle : Submodule.span ℝ (Set.range v) ≤ D.relative A :=
          Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
        have he := Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_eq_card hi, Fintype.card_fin, dim_of_contributing D ha])
        exact hne (relative_injective D (he.symm.trans hs))
      push Not at hmiss
      obtain ⟨j, hj⟩ := hmiss
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero, mul_zero]
    · simp
  · have hp : ¬ LinearIndependent ℝ (fun j => (D.relative L)ᗮ.starProjection (v j)) :=
      fun h => hi (LinearIndependent.of_comp (D.relative L)ᗮ.starProjection.toLinearMap h)
    rw [volume_zero hi, volume_zero hp]
    simp

/-- Sum over relative spaces before summing over tuples of the common degree. -/
theorem projection : ProjectionStatement.{u,v} := by
  intro ι _ _ _ E _ _ _ D L R hl Ω _ x hx z
  unfold LeviSpaces.inducedCoefficient
  have adjust (B : ι) : (D.d R L B : ℂ) * onFlat (D.relative B) x z =
      (D.d R L B : ℂ) * moment (degree D L R) x
        (fun i => if x i ∈ D.relative B then z i else 0) := by
    by_cases h : D.d R L B = 0
    · simp [h]
    rw [onFlat, dim_of_contributing D h]
  simp only [adjust, moment, mul_left_comm (D.d R L _ : ℂ) ((_ : ℂ)⁻¹) _,
    ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => projection_term D hl (x ∘ f) (z ∘ f) (hx.2 f)

omit [FiniteDimensional ℝ E] in
private theorem moment_congr [Fintype Ω] (n : ℕ) (y : Ω → E) (z w : Ω → ℂ)
    (h : ∀ j, y j ≠ 0 → z j = w j) : moment n y z = moment n y w := by
  unfold moment
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases hi : LinearIndependent ℝ (y ∘ f)
  · exact congrArg ((gramVolume (y ∘ f) : ℂ) * ·)
      (Finset.prod_congr rfl fun j _ => h (f j) (hi.ne_zero j))
  · simp [volume_zero hi]

/-- On each nonzero restricted vector the projected vector identity determines the scalar. -/
theorem restriction : RestrictionStatement.{u,v,r} := by
  intro ι _ _ _ E _ _ _ D L R hl Ω Ω' _ _ q x y c d hx hp hd I K _ _ χ ψ F _ _ _ _ a b he
  have hdim : finrank ℝ ↥(D.relative R ⊓ (D.relative L)ᗮ) = degree D L R := by
    rw [inf_comm, degree, ← Submodule.finrank_add_inf_finrank_orthogonal (D.relative_mono hl),
      Nat.add_sub_cancel_left]
  have hproj : (fun i => (D.relative L)ᗮ.starProjection (x i)) = y ∘ q := funext hp
  rw [projection ι E D L R hl Ω x hx, hproj, groupMoment E Ω Ω' q, onFlat, hdim]
  apply moment_congr
  intro j hj
  have hc : d j = ∑ i with q i = j, c i := by
    apply smul_left_injective ℝ hj
    dsimp only
    rw [hd, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, hp, (Finset.mem_filter.mp hi).2]
  by_cases hm : y j ∈ D.relative R ⊓ (D.relative L)ᗮ
  · rw [ite_eq_left hm, weight, hc, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hq := (Finset.mem_filter.mp hi).2
    have heval : eval (χ i) a = eval (ψ j) b := by
      rw [← hq]
      exact he i (hq.symm ▸ hj)
    simp only [weight, monomial, heval]
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro i hi
    exfalso
    apply hm
    rw [← (Finset.mem_filter.mp hi).2, ← hp]
    refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
    rw [Submodule.starProjection_orthogonal_val]
    exact (D.relative R).sub_mem (hx.1 i)
      (D.relative_mono hl ((D.relative L).starProjection_apply_mem _))

end BasisRestriction

open BasisRestriction in
/-- The signed basis formula and its restriction to an intermediate center. -/
theorem basisRestriction : BasisRestrictionStatement.{u,v,r} :=
  ⟨signedBasis, groupMoment, projection, restriction⟩

end Langlands.Endoscopy.Weighted
