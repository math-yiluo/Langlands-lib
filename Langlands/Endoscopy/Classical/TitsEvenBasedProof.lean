import Langlands.Endoscopy.Classical.TitsEvenBased
import Langlands.Endoscopy.Classical.TitsEvenFullClassificationProof
import Langlands.Endoscopy.Classical.TitsBCClassificationProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalPairNormalizer

/-! # The transporter of the Borel pair of an even orthogonal Levi -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even
namespace BasedTransport

open GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints _root_.Matrix

universe u v w

variable {n : ℕ} {a : Signed n} {L M : Levi .even n}

open Langlands.Endoscopy.ClassicalTits.Even.Geometry (I perm perm_rev)

theorem rev_val (i : I n) : i.rev.val = 2 * n - (i.val + 1) := rfl

theorem rev_exp (x : Lattice n) (i : I n) :
    exponent .even x i.rev = -exponent .even x i :=
  BC.Transporter.exp_rev (b := .sp) x i

theorem perm_exp (a : Signed n) (x : Lattice n) (i : I n) :
    exponent .even x (perm a i) = exponent .even (a.inverse.act x) i :=
  BC.Transporter.exp_row (b := .sp) a x i

/-- In type D the ordered pairs on different hyperbolic planes detect positive coroots. -/
theorem coroot_of_pair {i j : I n} (hij : i < j) (hne : i.rev ≠ j) :
    ∃ r ∈ positive .even n, ∀ x : Lattice n,
      dotProduct r x = exponent .even x i - exponent .even x j := by
  have first (u : Fin n) (v : I n) (h : left .even u < v) (he : (left .even u).rev ≠ v) :
      ∃ r ∈ positive .even n, ∀ x : Lattice n,
        dotProduct r x = exponent .even x (left .even u) - exponent .even x v := by
    rcases coord_cases _ v with ⟨z, rfl⟩ | ⟨_, z, rfl⟩ | ⟨hv, hv'⟩
    · exact ⟨_, Coroot.positive_iff.mpr (.inl ⟨u,z,h,rfl⟩), by simp [sub_dotProduct, axis, exponent_left]⟩
    · have huz : u ≠ z := by rintro rfl; exact he rfl
      have hp : axis u + axis z ∈ positive .even n := by
        rcases lt_or_gt_of_ne huz with hlt | hgt
        · exact Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, u,z,hlt,rfl⟩))
        · exact Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, z,u,hgt,add_comm _ _⟩))
      exact ⟨_, hp, by simp [add_dotProduct, axis, rev_exp, exponent_left]⟩
    · rw [rev_val] at hv'; have : v.val < 2 * n := v.isLt; omega
  by_cases hi : i.val < n
  · exact first ⟨i.val, hi⟩ j hij hne
  have hj : j.rev.val < n := by
    rw [rev_val]; rw [Fin.lt_def] at hij; have : j.val < 2 * n := j.isLt; omega
  have he : j.rev.rev ≠ i.rev := by rw [Fin.rev_rev]; exact hne.symm
  obtain ⟨r,hp,hr⟩ := first ⟨j.rev.val,hj⟩ i.rev (Fin.rev_lt_rev.mpr hij) he
  refine ⟨r,hp,fun x => ?_⟩
  have e : dotProduct r x = exponent .even x j.rev - exponent .even x i.rev := hr x
  rw [rev_exp, rev_exp] at e
  omega

theorem ordered (ha : L.Relative M a) {i j : I n} (hij : i < j) (hne : i.rev ≠ j)
    (he : exponent .even L.level i = exponent .even L.level j) : perm a i < perm a j := by
  obtain ⟨r,hp,hr⟩ := coroot_of_pair hij hne
  have h : r ∈ L.pos := Finset.mem_filter.mpr ⟨hp, by rw [hr,he,sub_self]⟩
  have ht := Coroot.height_pos (Finset.mem_filter.mp (ha.act_mem_pos_iff.mpr h)).1
  rw [BC.Transporter.dot_act, hr, ← perm_exp, ← perm_exp, sub_pos] at ht
  have hs : StrictAnti (exponent .even (BC.Transporter.height n)) :=
    fun _ _ h => BC.Transporter.exp_strict .sp n h
  exact hs.lt_iff_gt.mp ht

variable {K : Type v} [Field K] [CharZero K]

/-- A missing lower entry on the antidiagonal is detected by column isotropy. -/
theorem upper_of_off_rev {X : Square .even n K}
    (hcol : ∀ j, ∑ i, X i.rev j * X i j = 0)
    (hd : ∀ j, X j j ≠ 0) (ho : ∀ i j, j < i → i.rev ≠ j → X i j = 0) :
    ∀ i j, j < i → X i j = 0 := by
  intro i j hij
  by_cases he : i.rev = j
  · subst j
    have e := hcol i.rev
    rw [Finset.sum_eq_add_of_mem i i.rev (Finset.mem_univ _) (Finset.mem_univ _) hij.ne'] at e
    · rw [Fin.rev_rev] at e
      apply mul_left_cancel₀ (hd i.rev)
      linear_combination e / 2
    · intro k _ hk
      rcases lt_or_gt_of_ne hk.2 with h | h
      · have hl := Fin.rev_lt_rev.mpr h
        rw [Fin.rev_rev] at hl
        rw [ho _ _ (hij.trans hl) (by rw [Fin.rev_rev]; exact hk.2), zero_mul]
      · rw [ho _ _ h (Fin.rev_injective.ne hk.1), mul_zero]
  · exact ho _ _ hij he

variable {G : Type w} [Group G] [TopologicalSpace G] {A : Frame .even n K G}
  {D E : Parabolic G} {g z : G}

section Central
variable {F : Type u} [Field F] [CharZero F] [Algebra F K]

theorem same_level (h : A.Realizes L D F) (hg : g ∈ D.M ⊓ A.connected)
    (i j : I n) (hne : A.read g i j ≠ 0) : exponent .even L.level i = exponent .even L.level j := by
  have hl : L.level ∈ L.splitCenter :=
    ⟨h.2.1.2.2, fun _ hr => (Finset.mem_filter.mp hr).2⟩
  obtain ⟨c,hc⟩ := h.2.2 ⟨L.level,hl⟩
  let t : Fˣ := Units.mk0 2 two_ne_zero
  have e : (c t : G) * g = g * (c t : G) := congrArg Subtype.val ((hc.2.1 t).2 ⟨g,hg.1⟩ hg.2).eq
  have e' := congrArg A.read e
  rw [h.1.2.2, h.1.2.2, hc.1] at e'
  have e'' := congrArg (fun X => X i j) e'
  simp only [torus, Matrix.diagonal_mul, Matrix.mul_diagonal, Units.coe_map,
    t, Units.val_mk0] at e''
  rw [mul_comm (A.read g i j)] at e''
  have he := mul_right_cancel₀ hne e''
  change (algebraMap F K 2) ^ exponent .even L.level i = (algebraMap F K 2) ^ exponent .even L.level j at he
  rw [map_ofNat] at he
  apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
  apply Rat.cast_injective (α := K)
  simpa using he

end Central

omit [TopologicalSpace G] in
theorem conj_zero (hf : A.Faithful) (he : A.read z = matrix .even K a) (g : G) (i j : I n) :
    A.read (z * g * z⁻¹) (perm a i) (perm a j) = 0 ↔ A.read g i j = 0 := by
  have e : A.read (z * g * z⁻¹) * A.read z = A.read z * A.read g := by
    rw [← hf.2.2, inv_mul_cancel_right, hf.2.2]
  rw [he] at e
  have h := congrArg (fun X => X (perm a i) j) e
  have hj (k : I n) : matrix .even K a k j = if perm a j = k then coeff .even K a j else 0 := rfl
  have hi (k : I n) : matrix .even K a (perm a i) k = if k = i then coeff .even K a k else 0 := by
    change (if perm a k = perm a i then _ else _) = _
    simp only [(perm a).injective.eq_iff]
  simp only [Matrix.mul_apply, hj, hi, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  simpa only [mul_eq_zero, BC.Transporter.coeff_ne, or_false, false_or, eq_iff_iff] using
    congrArg (· = (0 : K)) h

omit [CharZero K] [TopologicalSpace G] in
/-- Conjugating by a diagonal matrix preserves every zero entry. -/
theorem diag_conj (hf : A.Faithful) (hd : A.Diagonal z) (g : G) (i j : I n) :
    A.read (z * g * z⁻¹) i j = 0 ↔ A.read g i j = 0 := by
  have e : A.read (z * g * z⁻¹) * A.read z = A.read z * A.read g := by
    rw [← hf.2.2, inv_mul_cancel_right, hf.2.2]
  have hn (k : I n) : A.read z k k ≠ 0 := by
    apply (Matrix.IsUpperTriangular.det_ne_zero_iff (M := A.read z)
      (fun {_ _} h => hd _ _ h.ne')).mp _ k
    exact Matrix.det_ne_zero_of_left_inverse (B := A.read z⁻¹) (by rw [← hf.2.2,inv_mul_cancel,hf.2.1])
  have h := congrArg (fun X => X i j) e
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single i] at h
  · simpa only [mul_eq_zero, hn, or_false, false_or, eq_iff_iff] using congrArg (· = (0 : K)) h
  · intro k _ hk; rw [hd _ _ hk.symm,zero_mul]
  · simp
  · intro k _ hk; rw [hd _ _ hk,mul_zero]
  · simp

omit [CharZero K] [TopologicalSpace G] in
theorem diag_iff {x y : G} (P : Equiv.Perm (I n))
    (hz : ∀ i j, A.read y (P i) (P j) = 0 ↔ A.read x i j = 0) :
    A.Diagonal x ↔ A.Diagonal y := by
  constructor
  · intro h i j
    obtain ⟨i,rfl⟩ := P.surjective i
    obtain ⟨j,rfl⟩ := P.surjective j
    exact fun e => (hz i j).mpr (h i j (mt (congrArg P) e))
  · exact fun h i j e => (hz i j).mp (h _ _ (P.injective.ne e))

omit [CharZero K] [TopologicalSpace G] in
theorem diag_ne (hf : A.Faithful) (h : A.Upper g) (i : I n) : A.read g i i ≠ 0 := by
  apply (Matrix.IsUpperTriangular.det_ne_zero_iff (M := A.read g) (fun {_ _} h' => h _ _ h')).mp _ i
  exact Matrix.det_ne_zero_of_left_inverse (B := A.read g⁻¹) (by rw [← hf.2.2,inv_mul_cancel,hf.2.1])

variable {F : Type u} [Field F] [CharZero F] [Algebra F K]

/-- Orthogonality is needed only on the individual columns of connected elements. -/
def Isotropic (A : Frame .even n K G) : Prop :=
  ∀ g ∈ A.connected, ∀ j, ∑ i, A.read g i.rev j * A.read g i j = 0

theorem representative (h : A.Realizes L D F) (hc : Isotropic A) (ha : L.Relative M a)
    (he : A.read z = matrix .even K a) (hz : A.CarriesConnected D E z) : A.Based D E z := by
  refine ⟨hz, fun g hg => ?_⟩
  have eq := conj_zero h.1 he g
  refine ⟨⟨?_,?_⟩, diag_iff (perm a) eq⟩
  · intro hu
    refine upper_of_off_rev (hc _ ((hz _).mp hg).2) ?_ ?_
    · intro j
      obtain ⟨j,rfl⟩ := (perm a).surjective j
      exact mt (eq _ _).mp (diag_ne h.1 hu _)
    intro i j
    obtain ⟨i,rfl⟩ := (perm a).surjective i
    obtain ⟨j,rfl⟩ := (perm a).surjective j
    intro hij hn
    apply (eq _ _).mpr
    by_contra hne
    have hlt := lt_of_le_of_ne (le_of_not_gt (fun e => hne (hu _ _ e)))
      (fun e => hij.ne' (congrArg (perm a) e))
    rw [← perm_rev] at hn
    exact (ordered ha hlt (mt (congrArg (perm a)) hn) (same_level h hg _ _ hne)).not_gt hij
  · intro hu
    refine upper_of_off_rev (hc _ hg.2) (fun i => mt (eq _ _).mpr (diag_ne h.1 hu _)) ?_
    intro i j hij hn
    by_contra hne
    have hlt := ordered ha hij (fun e => hn (by rw [← e, Fin.rev_rev])) (same_level h hg _ _ hne).symm
    exact hne ((eq _ _).mp (hu _ _ hlt))

omit [CharZero K] in
theorem based_mul (hz : A.Based D E z) (hg : g ∈ D.M ⊓ A.connected) :
    A.Based D E (z * g) ↔ A.Based D D g := by
  let H := D.M ⊓ A.connected
  have h : A.CarriesConnected D D g :=
    Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (H := H) hg)
  have e (x : G) : z * g * x * (z * g)⁻¹ = z * (g * x * g⁻¹) * z⁻¹ := by group
  constructor
  · intro hb
    refine ⟨h,fun x hx => ?_⟩
    have he := hb.2 x hx
    rw [e] at he
    have hf := hz.2 _ ((h x).mp hx)
    exact ⟨he.1.trans hf.1.symm,he.2.trans hf.2.symm⟩
  · intro hb
    refine ⟨fun x => ?_,fun x hx => ?_⟩
    · rw [e]; exact (h x).trans (hz.1 _)
    · rw [e]
      have hf := hz.2 _ ((h x).mp hx)
      exact ⟨(hb.2 x hx).1.trans hf.1,(hb.2 x hx).2.trans hf.2⟩

/-- Reduce the two transporter descriptions to the connected Levi and its pair normalizer. -/
theorem weyl (h : A.Realizes L D F) (hc : Isotropic A) (ht : A.Transport L M D E)
    (hcl : A.Classifies L M D E)
    (hn : ∀ g ∈ D.M ⊓ A.connected, A.Based D D g → A.Diagonal g) :
    A.WeylRange L M D E := by
  have lift (a : Signed n) (ha : A.Allows a) (hr : L.Relative M a) :
      ∃ z, A.read z = matrix .even K a ∧ A.Based D E z := by
    obtain ⟨z,he,hz,_⟩ := ht a ha hr
    exact ⟨z,he,representative h hc hr he hz⟩
  refine ⟨hcl,lift,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨a,⟨ha,hr,g,hg,e⟩,hu⟩ := (hcl x).mp hx.1
    obtain ⟨z,he,hz⟩ := lift a ha hr
    refine ⟨a,⟨ha,hr,g,hg,?_,e⟩,?_⟩
    · rw [← he, ← h.1.2.2] at e
      rw [h.1.1 e] at hx
      exact hn g hg ((based_mul hz hg).mp hx)
    · rintro b ⟨hb,hb',y,hy,_,ey⟩
      exact hu b ⟨hb,hb',y,hy,ey⟩
  · rintro ⟨a,⟨ha,hr,g,hg,hd,e⟩,_⟩
    obtain ⟨z,he,hz⟩ := lift a ha hr
    rw [← he, ← h.1.2.2] at e
    rw [h.1.1 e, based_mul hz hg]
    refine ⟨Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (H := D.M ⊓ A.connected) hg),
      fun y _ => ?_⟩
    have eq := diag_conj h.1 hd y
    exact ⟨⟨fun hy i j e => (eq _ _).mpr (hy i j e), fun hy i j e => (eq _ _).mp (hy i j e)⟩,
      diag_iff (Equiv.refl _) eq⟩

section Rational

open EvenOrthogonal (Index Half full changeBasis sourceMatrix position standardBorel standardTorus
  pairNormalizer sourceStatement pairNormalizerStatement standardFlagStatement StandardFlag)
open EvenOrthogonal.MatrixModel (coord mid mid' mid_ne_mid' wingBasis wingInvMap wingInvMap_apply
  points standardParabolic basis cells standardParabolic_P standardParabolic_M)
open EvenOrthogonal.MatrixModel.Comparison
open EvenOrthogonal.MatrixModel.Comparison renaming specialEquiv → rationalEquiv
open GroupScheme.OrthogonalMatrix (polarMatrix)

variable {m : ℕ} {d : Fˣ} {r : K}

omit [CharZero F] [CharZero K] [Algebra F K] in
theorem coord_swap (i : Index m) : coord m i.swap = (coord m i).rev := by
  apply Fin.ext
  rw [Fin.val_rev, coord_val, coord_val]
  rcases i with (_|i)|(_|i) <;> simp [position, SplitBC.size] <;> omega

omit [CharZero F] [Algebra F K] in
theorem change (hr : r ≠ 0) :
    ((wingBasis m r hr)⁻¹).val.submatrix (coordEquiv m) (coordEquiv m) = changeBasis m r := by
  ext i j
  change wingInvMap m r (Pi.single (coord m j) 1) (coord m i) = _
  rw [wingInvMap_apply, ← coord_inl_none, ← coord_inr_none]
  simp only [(coord_injective m).eq_iff, Pi.single_apply]
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;> simp [changeBasis]

theorem read_source (hr : r ^ 2 = algebraMap F K d) (g : EvenOrthogonal.special m d) :
    ((frame m d r hr).read (rationalEquiv m d g)).submatrix (coordEquiv m) (coordEquiv m) =
      sourceMatrix r g.val := by
  let W := wingBasis m r (root_ne_zero hr)
  have hw : W.val.submatrix (coordEquiv m) (coordEquiv m) = (changeBasis m r)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← change (m := m) (root_ne_zero hr), Matrix.submatrix_mul_equiv]
    change ((W⁻¹).val * W.val).submatrix _ _ = _
    rw [W.inv_mul, Matrix.submatrix_one_equiv]
  have hm : (rep m d g.val).val.submatrix (coordEquiv m) (coordEquiv m) =
      EvenOrthogonal.matrix g.val := by ext; exact rep_apply _ _ _
  change ((W⁻¹).val * ((rep m d g.val).val.map (algebraMap F K)) * W.val).submatrix _ _ = _
  rw [← Matrix.submatrix_mul_equiv _ _ _ (coordEquiv m),
    ← Matrix.submatrix_mul_equiv _ _ _ (coordEquiv m), hw, sourceMatrix, ← change (m := m) (root_ne_zero hr)]
  have hmap : ((rep m d g.val).val.map (algebraMap F K)).submatrix (coordEquiv m) (coordEquiv m) =
      (EvenOrthogonal.matrix g.val).map (algebraMap F K) := congrArg (·.map (algebraMap F K)) hm
  rw [hmap]

omit [CharZero F] [CharZero K] in
theorem map_source {E : Type*} [Field E] [Algebra F E] {s : E}
    (f : E →ₐ[F] K) (hc : IsUnit (changeBasis m s)) (g : full m d) :
    (sourceMatrix s g).map f = sourceMatrix (f s) g := by
  have hC : (changeBasis m s).map f = changeBasis m (f s) := by
    ext i j
    rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
      simp [changeBasis, apply_ite f]
  have hI : ((changeBasis m s)⁻¹).map f = (changeBasis m (f s))⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hC, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hc),
      Matrix.map_one _ (map_zero f) (map_one f)]
  have hA : ((EvenOrthogonal.matrix g).map (algebraMap F E)).map f =
      (EvenOrthogonal.matrix g).map (algebraMap F K) := by
    ext i j
    exact f.commutes _
  rw [sourceMatrix, sourceMatrix, Matrix.map_mul, Matrix.map_mul, hC, hI, hA]

omit [CharZero K] [Algebra F K] [CharZero F] in
theorem polar_column (A : Matrix (Index m) (Index m) K)
    (ha : Aᵀ * polarMatrix (Half m) K * A = polarMatrix (Half m) K) (j : Index m) :
    ∑ i, A i.swap j * A i j = 0 := by
  have he (i k : Index m) : polarMatrix (Half m) K i k = if i = k.swap then 1 else 0 := by
    cases i <;> cases k <;> simp [polarMatrix, Matrix.one_apply]
  have h := congrArg (fun X => X j j) ha
  have hn : j ≠ j.swap := by cases j <;> simp
  rw [Matrix.mul_apply, he, ite_eq_right hn] at h
  simpa only [Matrix.mul_apply, he, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_one, Matrix.transpose_apply] using h

omit [CharZero K] in
open Polynomial in
/-- The split Borel and isotropy tests descend to the splitting field inside `K`. -/
theorem source_tests (hr : r ^ 2 = algebraMap F K d) (g : EvenOrthogonal.special m d) :
    (g.val ∈ standardBorel m d ↔ (sourceMatrix r g.val).BlockTriangular (position m)) ∧
    ∀ j, ∑ i, sourceMatrix r g.val i.swap j * sourceMatrix r g.val i j = 0 := by
  let p : Polynomial F := X ^ 2 - C d.val
  have hp : (p.map (algebraMap F K)).Splits := by
    have he : p.map (algebraMap F K) = (X - C r) * (X - C (-r)) := by
      simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hr, map_pow, map_neg]
      ring
    rw [he]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  let T := IntermediateField.adjoin F (p.rootSet K)
  let : p.IsSplittingField F T := IntermediateField.adjoin_rootSet_isSplittingField hp
  let : IsGalois F T := IsGalois.of_separable_splitting_field
    (p := p) (separable_X_pow_sub_C d.val (by norm_num) d.ne_zero)
  have hmem : r ∈ p.rootSet K := by
    rw [Polynomial.mem_rootSet]
    exact ⟨X_pow_sub_C_ne_zero (by decide) _, by simp [p, hr]⟩
  let s : T := ⟨r, IntermediateField.subset_adjoin F (p.rootSet K) hmem⟩
  have hs : s ^ 2 = algebraMap F T d.val := Subtype.ext hr
  obtain ⟨hc,_,_,_,_,_,hb,ha⟩ := sourceStatement F m d T s hs
  have he : (sourceMatrix s g.val).map T.val = sourceMatrix r g.val := map_source T.val hc g.val
  rw [← he]
  constructor
  · have eb : g.val ∈ standardBorel m d ↔ g ∈ EvenOrthogonal.borel m d := by
      constructor
      · rintro ⟨y,hy,e⟩
        exact (show y = g from Subtype.ext e) ▸ hy
      · exact fun h => ⟨g,h,rfl⟩
    rw [eb,hb]
    constructor
    · exact fun h _ _ e => (map_eq_zero_iff T.val T.val.injective).mpr (h e)
    · exact fun h _ _ e => (map_eq_zero_iff T.val T.val.injective).mp (h e)
  · intro j
    have h := polar_column _ (((ha _).mp ⟨g.val,rfl⟩).1) j
    simpa only [map_sum,map_mul,map_zero,Matrix.map_apply] using congrArg T.val h

/-- The map from the special matrix group to the rational full isometry group. -/
def toFull (m : ℕ) (d : Fˣ) : points m d →* full m d :=
  (EvenOrthogonal.special m d).subtype.comp (rationalEquiv m d).symm.toMonoidHom

omit [CharZero K] [Algebra F K] in
theorem toFull_range : (toFull m d).range = EvenOrthogonal.special m d := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ((rationalEquiv m d).symm x).property
  · intro hg
    refine ⟨rationalEquiv m d ⟨g,hg⟩,?_⟩
    exact congrArg Subtype.val ((rationalEquiv m d).symm_apply_apply ⟨g,hg⟩)

theorem tests (hr : r ^ 2 = algebraMap F K d) (g : points m d) :
    ((frame m d r hr).Upper g ↔ toFull m d g ∈ standardBorel m d) ∧
    ((frame m d r hr).Diagonal g ↔ toFull m d g ∈ standardTorus m d) ∧
    ∀ j, ∑ i, (frame m d r hr).read g i.rev j * (frame m d r hr).read g i j = 0 := by
  obtain ⟨g,rfl⟩ := (rationalEquiv m d).surjective g
  rw [show toFull m d (rationalEquiv m d g) = g.val from
    congrArg Subtype.val ((rationalEquiv m d).symm_apply_apply g)]
  rw [(source_tests hr g).1, (pairNormalizerStatement F m d).2 K r hr, ← read_source hr]
  refine ⟨⟨fun h _ _ e => h _ _ e,?_⟩,⟨fun h i j e => h _ _ ((coordEquiv m).injective.ne e),?_⟩,?_⟩
  · intro h i j
    obtain ⟨i,rfl⟩ := (coordEquiv m).surjective i
    obtain ⟨j,rfl⟩ := (coordEquiv m).surjective j
    exact fun e => h (i := i) (j := j) e
  · intro h i j
    obtain ⟨i,rfl⟩ := (coordEquiv m).surjective i
    obtain ⟨j,rfl⟩ := (coordEquiv m).surjective j
    exact fun e => h i j (mt (congrArg (coordEquiv m)) e)
  · intro j
    obtain ⟨j,rfl⟩ := (coordEquiv m).surjective j
    let X := (frame m d r hr).read (rationalEquiv m d g)
    refine (Equiv.sum_comp (coordEquiv m) (fun i => X i.rev (coord m j) * X i (coord m j))).symm.trans ?_
    have h := (source_tests hr g).2 j
    rw [← read_source hr] at h
    change (∑ i : Index m, X (coord m i.swap) (coord m j) * X (coord m i) (coord m j)) = 0 at h
    simp only [coord_swap] at h
    exact h

section Padic
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (P : PadicField.{u} p) {d : P.Carrierˣ}

/-- The unipotent radical of every standard parabolic preserves the common flag. -/
theorem radical (s : StandardFlag m d) : (standardParabolic P s).N ≤
    (standardBorel m d).comap (toFull m d) := by
  intro x hx
  obtain ⟨g,rfl⟩ := (rationalEquiv m d).surjective x
  rw [Subgroup.mem_comap, show toFull m d (rationalEquiv m d g) = g.val from
    congrArg Subtype.val ((rationalEquiv m d).symm_apply_apply g)]
  refine ⟨g,?_,rfl⟩
  rw [SetLike.mem_coe, EvenOrthogonal.borel, Subgroup.mem_iInf]
  intro k
  have hk : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  have hb : (SplitBC.flag .sp (m + 1) P.Carrier k.val).map (Matrix.toLin' (basis s).val) =
      (EvenOrthogonal.flag m P.Carrier k.val).map
        (transport m P.Carrier : EvenOrthogonal.Space m P.Carrier →ₗ[P.Carrier] _) := by
    rw [map_flag hk]
    rcases s with ⟨c, _ | w⟩
    · rw [basis_none, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
    · rw [basis_some, toLin'_wingBasis, wingMap_flag (EvenOrthogonal.MatrixModel.wing_ne_zero w) hk]
  change (EvenOrthogonal.flag m P.Carrier k.val).map g.val.val.toLinearMap = _
  rw [← map_transport_eq_iff, ← hb, map_conj_eq_iff, map_eq_iff,
    SplitBC.LeviBlocks.flag_map_le_iff, SplitBC.LeviBlocks.flag_map_le_iff]
  have hu := SplitBC.unipotentSubgroup_le_upperUnipotent (SplitBC.cutLabel_monotone (b := .sp) (cells s))
    (F := P.Carrier) ((Aubert.General.mem_conjugateSubgroup _ _ (rep m d g.val)).mp hx)
  exact ⟨fun _ _ hi hj => hu.1 (hj.trans_le hi),fun _ _ hi hj =>
    (Subgroup.inv_mem _ hu).1 (hj.trans_le hi)⟩

/-- Inside a semidirect decomposition a subgroup containing the radical is
    generated by its Levi intersection and the radical. -/
theorem factor {B : Subgroup G} (h : B ≤ D.P) (hu : D.N ≤ B) : B = (D.M ⊓ B) ⊔ D.N := by
  refine le_antisymm (fun x hx => ?_) (sup_le inf_le_right hu)
  let y := D.split.projection ⟨x,h hx⟩
  have he : (y.val)⁻¹ * x ∈ D.N := D.split.projection_inv_mul_mem ⟨x,h hx⟩
  have hy : y.val ∈ B := by
    have := B.mul_mem hx (B.inv_mem (hu he))
    simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using this
  have hmem : y.val ∈ (D.M ⊓ B) ⊔ D.N := Subgroup.mem_sup_left ⟨y.2,hy⟩
  simpa only [mul_inv_cancel_left] using Subgroup.mul_mem _ hmem (Subgroup.mem_sup_right he)

theorem normalizes {B : Subgroup G} (h : B ≤ D.P) (hu : D.N ≤ B) (hg : g ∈ D.M)
    (hn : ∀ x ∈ D.M, x ∈ B ↔ g * x * g⁻¹ ∈ B) : g ∈ Subgroup.normalizer (B : Set G) := by
  rw [factor h hu]
  refine Subgroup.inf_normalizer_le_normalizer_sup _ _ ⟨?_,D.split.levi_le_normalizer hg⟩
  intro x
  have he := Subgroup.mem_normalizer_iff.mp (D.M.le_normalizer hg) x
  exact ⟨fun hx => ⟨he.mp hx.1,(hn x hx.1).mp hx.2⟩,
    fun hx => ⟨he.mpr hx.1,(hn x (he.mpr hx.1)).mpr hx.2⟩⟩

variable [Algebra P.Carrier K]

theorem rigidity (hr : r ^ 2 = algebraMap P.Carrier K d) (s : StandardFlag m d)
    (x : points m d) (hx : x ∈ (standardParabolic P s).M)
    (hb : ∀ y ∈ (standardParabolic P s).M,
      ((frame m d r hr).Upper y ↔ (frame m d r hr).Upper (x * y * x⁻¹)) ∧
      ((frame m d r hr).Diagonal y ↔ (frame m d r hr).Diagonal (x * y * x⁻¹))) :
    (frame m d r hr).Diagonal x := by
  let B := (standardBorel m d).comap (toFull m d)
  let T := (standardTorus m d).comap (toFull m d)
  have hf := standardFlagStatement P.Carrier m d s
  have hB : B ≤ (standardParabolic P s).P := by
    rw [standardParabolic_P]
    intro y hy
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf]
    exact hf.2.2.1 hy
  have hT : T ≤ (standardParabolic P s).M := by
    rw [standardParabolic_M]
    intro y hy
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf]
    exact hf.2.2.2.1 hy
  have hrB : standardBorel m d ≤ (toFull m d).range := by
    rw [toFull_range]
    exact hf.2.2.1.trans inf_le_left
  have hrT : standardTorus m d ≤ (toFull m d).range := inf_le_left.trans hrB
  have hN : toFull m d x ∈ pairNormalizer m d := by
    constructor
    · change x ∈ (Subgroup.normalizer (standardTorus m d : Set (full m d))).comap (toFull m d)
      rw [Subgroup.comap_normalizer_eq_of_le_range hrT]
      intro y
      have iffM := Subgroup.mem_normalizer_iff.mp ((standardParabolic P s).M.le_normalizer hx) y
      have iffT (hy : y ∈ (standardParabolic P s).M) : y ∈ T ↔ x * y * x⁻¹ ∈ T :=
        (tests hr y).2.1.symm.trans ((hb y hy).2.trans (tests hr _).2.1)
      exact ⟨fun h => (iffT (hT h)).mp h,fun h => (iffT (iffM.mpr (hT h))).mpr h⟩
    · change x ∈ (Subgroup.normalizer (standardBorel m d : Set (full m d))).comap (toFull m d)
      rw [Subgroup.comap_normalizer_eq_of_le_range hrB]
      exact normalizes hB (radical P s) hx fun y hy =>
        (tests hr y).1.symm.trans ((hb y hy).1.trans (tests hr _).1)
  apply (tests hr x).2.1.mpr
  rw [← (pairNormalizerStatement.{u,v} P.Carrier m d).1.1]
  exact ⟨hN, ((rationalEquiv m d).symm x).property⟩

end Padic
end Rational
end BasedTransport

open BasedTransport
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
attribute [local instance] SplitBC.padic_charZero
universe u v

/-- The two pair transporters from the geometry and connected Levi transporters. -/
theorem based_of_geometry (hg : GeometryStatement.{u,v}) (hfg : FullGeometryStatement.{u,v})
    (hcl : ClassifiesStatement.{u,v}) (hfcl : FullClassifiesStatement.{u,v}) :
    BasedStatement.{u,v} := by
  intro p _ F m d K _ _ _ r hr s t
  constructor
  · refine weyl (hg F m d K r hr s).1 (fun x _ => (tests hr x).2.2)
      ((hg F m d K r hr s).2.2 t) (hcl F m d K r hr s t) ?_
    exact fun x hx hb => rigidity F hr s x hx.1 fun y hy => hb.2 y ⟨hy, Subgroup.mem_top _⟩
  · intro D E hD hE
    refine weyl (hfg F m d K r hr s D hD).1
      (fun x hx => (tests hr (⟨x.val, hx⟩ : points m d)).2.2)
      ((hfg F m d K r hr s D hD).2.2 t E hE) (hfcl F m d K r hr s t D E hD hE) ?_
    intro x hx hb
    apply rigidity F hr (stableFlag s) (⟨x.val,hx.2⟩ : points m d)
    · have h := hx.1
      rw [hD] at h
      exact h
    · intro y hy
      let z : fullPoints m d := ⟨y.val,y.property.1⟩
      exact hb.2 z ⟨by rw [hD]; exact hy, y.property⟩

/-- Rational transporters of the connected Levi and of its Borel pair, in both groups. -/
theorem based : BasedStatement.{u,v} :=
  based_of_geometry geometry fullGeometry classifies fullClassifies

end Langlands.Endoscopy.ClassicalTits.Even
