import Langlands.GroupScheme.VectorBilinearCoordinateChange

/-! # Quadratic normal form of lattice subgroups of vector bilinear coordinate groups

Let `A` be a ring with an algebra `K`, and `c` the cocycle coefficients of a vector bilinear
coordinate group over `K`. Let `R` be a subgroup of its points such that the vector coordinates
of the points of `R` are exactly the lattice `B_V Aᵈ`, the central coordinates of the points of
`R` with vanishing vector coordinate are exactly the lattice `B_W Aᵐ` (a point `(0, w)` lies in
`R` if and only if `w ∈ B_W Aᵐ`), and `R` is stable under the scalings `(x, w) ↦ (u x, u² w)` by
units `u` of `A`. Then `R` is the image of the integral points of a vector bilinear coordinate
group over `A` under a quadratic coordinate change `(a, b) ↦ (B_V a, B_W b + q(a))`. This needs
every element of `A` to be a sum of two units and a unit `u` with `1 - u` a unit.
-/

noncomputable section

universe u v

namespace Langlands.GroupScheme.VectorBilinearCoordinate

section FormLemmas

variable {S : Type*} [CommRing S] {ι κ : Type v} [Fintype ι] (c : ι → ι → κ → S)

theorem form_smul_left (r : S) (a a' : ι → S) : form c (r • a) a' = r • form c a a' := by
  funext k
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_smul_right (r : S) (a a' : ι → S) : form c a (r • a') = r • form c a a' := by
  funext k
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_neg_right (a a' : ι → S) : form c a (-a') = -form c a a' := by
  funext k
  simp only [form, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

end FormLemmas

namespace Coordinates

variable {S : Type*} [CommRing S] {ι κ : Type v} [Fintype ι] {c : ι → ι → κ → S}

theorem vec_mul_inv_of_vec_eq {x y : Coordinates c} (h : x.vec = y.vec) : (x * y⁻¹).vec = 0 := by
  rw [vec_mul, vec_inv, h, add_neg_cancel]

theorem center_mul_inv_of_vec_eq {x y : Coordinates c} (h : x.vec = y.vec) :
    (x * y⁻¹).center = x.center - y.center := by
  rw [center_mul, center_inv, vec_inv, h, form_neg_right]
  abel

theorem eq_mul_center (x : Coordinates c) (z : κ → S) :
    (⟨x.vec, x.center + z⟩ : Coordinates c) = x * ⟨0, z⟩ := by
  ext k
  · simp
  · simp

variable {T : Type*} [CommRing T] {d : ι → ι → κ → T}

/-- A ring isomorphism carrying the cocycle coefficients to the cocycle coefficients induces an
isomorphism of vector bilinear coordinate groups. -/
def mapEquiv (f : S ≃+* T) (hf : ∀ i j k, f (c i j k) = d i j k) :
    Coordinates c ≃* Coordinates d where
  toFun := map f.toRingHom hf
  invFun := map f.symm.toRingHom (fun i j k => by
    rw [← hf]
    exact f.symm_apply_apply _)
  left_inv x := by
    ext l
    · exact f.symm_apply_apply _
    · exact f.symm_apply_apply _
  right_inv x := by
    ext l
    · exact f.apply_symm_apply _
    · exact f.apply_symm_apply _
  map_mul' := (map f.toRingHom hf).map_mul

@[simp] theorem vec_mapEquiv (f : S ≃+* T) (hf : ∀ i j k, f (c i j k) = d i j k)
    (x : Coordinates c) (i : ι) : (mapEquiv f hf x).vec i = f (x.vec i) := rfl

@[simp] theorem center_mapEquiv (f : S ≃+* T) (hf : ∀ i j k, f (c i j k) = d i j k)
    (x : Coordinates c) (k : κ) : (mapEquiv f hf x).center k = f (x.center k) := rfl

end Coordinates

section NormalForm

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] {d m : ℕ}
  {c : Fin d → Fin d → Fin m → K}

open Coordinates

theorem matrixVec_single (M : Fin d → Fin d → K) (i : Fin d) :
    matrixVec M (Pi.single i 1) = M i := by
  funext k
  simp [matrixVec, Pi.single_apply]

theorem matrixVec_smul' {n n' : ℕ} (M : Fin n → Fin n' → K) (r : K) (x : Fin n → K) :
    matrixVec M (r • x) = r • matrixVec M x := by
  funext l
  simp only [matrixVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_smul_single (q : Fin d → Fin d → Fin m → K) (r : K) (i : Fin d) :
    quad q (r • Pi.single i 1) = r ^ 2 • q i i := by
  funext l
  simp only [quad, form, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem form_eq_rows (M : Fin d → Fin d → K) (i j : Fin d) (l : Fin m) :
    ∑ k, ∑ k', M i k * M j k' * c k k' l = form c (M i) (M j) l := by
  simp only [form]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring

variable (R : Subgroup (Coordinates c)) (BV : (Matrix (Fin d) (Fin d) K)ˣ)
  (BW : (Matrix (Fin m) (Fin m) K)ˣ)

/-- **Quadratic normal form of lattice subgroups.** -/
theorem exists_quadMap_of_subgroup
    (hV : ∀ p ∈ R, ∃ a : Fin d → A, p.vec =
      matrixVec (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j) (fun i => algebraMap A K (a i)))
    (hV' : ∀ a : Fin d → A, ∃ p ∈ R, p.vec =
      matrixVec (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j) (fun i => algebraMap A K (a i)))
    (hW : ∀ w : Fin m → K, (⟨0, w⟩ : Coordinates c) ∈ R ↔ ∃ b : Fin m → A, w =
      matrixVec (fun i j => (BW : Matrix (Fin m) (Fin m) K) i j) (fun l => algebraMap A K (b l)))
    (hscale : ∀ u : Aˣ, ∀ p ∈ R,
      (⟨algebraMap A K u • p.vec, algebraMap A K u ^ 2 • p.center⟩ : Coordinates c) ∈ R)
    (hsum : ∀ a : A, ∃ u u' : Aˣ, a = u + u') (hunit : ∃ u : Aˣ, IsUnit (1 - (u : A))) :
    ∃ (q : Fin d → Fin d → Fin m → K) (cA : Fin d → Fin d → Fin m → A),
      IsQuadCompatible (fun i j l => algebraMap A K (cA i j l)) c
        (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j)
        (fun i j => (BW : Matrix (Fin m) (Fin m) K) i j) q ∧
      ∀ p : Coordinates c, p ∈ R ↔ ∃ (a : Fin d → A) (b : Fin m → A),
        p.vec = matrixVec (fun i j => (BV : Matrix (Fin d) (Fin d) K) i j)
            (fun i => algebraMap A K (a i)) ∧
          p.center = matrixVec (fun i j => (BW : Matrix (Fin m) (Fin m) K) i j)
              (fun l => algebraMap A K (b l)) +
            quad q (fun i => algebraMap A K (a i)) := by
  classical
  -- notation
  set MV : Fin d → Fin d → K := fun i j => (BV : Matrix (Fin d) (Fin d) K) i j with hMV
  set MW : Fin m → Fin m → K := fun i j => (BW : Matrix (Fin m) (Fin m) K) i j with hMW
  -- the lattice of central coordinates is an `A`-module
  have hWmod : ∀ (r : A) (w : Fin m → K), (⟨0, w⟩ : Coordinates c) ∈ R →
      (⟨0, algebraMap A K r • w⟩ : Coordinates c) ∈ R := by
    intro r w hw
    obtain ⟨b, rfl⟩ := (hW w).1 hw
    refine (hW _).2 ⟨r • b, ?_⟩
    rw [← matrixVec_smul']
    congr 1
    funext l
    simp
  have hWunit : ∀ (u : Aˣ) (w : Fin m → K),
      (⟨0, algebraMap A K u • w⟩ : Coordinates c) ∈ R → (⟨0, w⟩ : Coordinates c) ∈ R := by
    intro u w hw
    have h := hWmod (↑u⁻¹) _ hw
    rwa [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul] at h
  -- points over the rows of `B_V`
  have hrow : ∀ i, ∃ p ∈ R, p.vec = MV i := by
    intro i
    obtain ⟨p, hp, hpv⟩ := hV' (Pi.single i 1)
    refine ⟨p, hp, hpv.trans ?_⟩
    have : (fun j => algebraMap A K ((Pi.single i (1 : A) : Fin d → A) j)) = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [this, matrixVec_single]
  choose pt hpt hptv using hrow
  set w : Fin d → Fin m → K := fun i => (pt i).center with hw
  -- scaled points
  have hscaled : ∀ (u : Aˣ) (i : Fin d),
      (⟨algebraMap A K u • MV i, algebraMap A K u ^ 2 • w i⟩ : Coordinates c) ∈ R := by
    intro u i
    have h := hscale u (pt i) (hpt i)
    rwa [hptv i] at h
  -- Claim A: `β(vᵢ, vᵢ) - 2 wᵢ` is a central lattice vector
  obtain ⟨u₀, hu₀⟩ := hunit
  have hclaimA : ∀ i, (⟨0, form c (MV i) (MV i) - (2 : K) • w i⟩ : Coordinates c) ∈ R := by
    intro i
    set u₁ : Aˣ := hu₀.unit with hu₁
    have hsum1 : algebraMap A K u₀ + algebraMap A K u₁ = 1 := by
      rw [hu₁, IsUnit.unit_spec, ← map_add, add_sub_cancel, map_one]
    set x : Coordinates c := (⟨algebraMap A K u₀ • MV i, algebraMap A K u₀ ^ 2 • w i⟩ :
      Coordinates c) * ⟨algebraMap A K u₁ • MV i, algebraMap A K u₁ ^ 2 • w i⟩ with hx
    have hxR : x ∈ R := R.mul_mem (hscaled u₀ i) (hscaled u₁ i)
    have hxv : x.vec = (pt i).vec := by
      rw [hx, vec_mul, hptv i, ← add_smul, hsum1, one_smul]
    have hmem := R.mul_mem hxR (R.inv_mem (hpt i))
    have hv0 : (x * (pt i)⁻¹).vec = 0 := vec_mul_inv_of_vec_eq hxv
    have hc0 : (x * (pt i)⁻¹).center = algebraMap A K (u₀ * u₁) •
        (form c (MV i) (MV i) - (2 : K) • w i) := by
      rw [center_mul_inv_of_vec_eq hxv, hx, center_mul]
      simp only [form_smul_left, form_smul_right]
      have h1 : algebraMap A K u₁ = 1 - algebraMap A K u₀ := by rw [← hsum1]; ring
      rw [h1, map_mul, h1]
      funext l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw]
      ring
    have hmem' : (⟨0, algebraMap A K (u₀ * u₁) • (form c (MV i) (MV i) - (2 : K) • w i)⟩ :
        Coordinates c) ∈ R := by
      have : x * (pt i)⁻¹ = ⟨0, algebraMap A K (u₀ * u₁) •
          (form c (MV i) (MV i) - (2 : K) • w i)⟩ := Coordinates.ext hv0 hc0
      rwa [this] at hmem
    exact hWunit (u₀ * u₁) _ hmem'
  -- Claim B: commutators of the row points are central lattice vectors
  have hclaimB : ∀ i j,
      (⟨0, form c (MV i) (MV j) - form c (MV j) (MV i)⟩ : Coordinates c) ∈ R := by
    intro i j
    have hxv : (pt i * pt j).vec = (pt j * pt i).vec := by
      rw [vec_mul, vec_mul, add_comm]
    have hmem := R.mul_mem (R.mul_mem (hpt i) (hpt j)) (R.inv_mem (R.mul_mem (hpt j) (hpt i)))
    have : pt i * pt j * (pt j * pt i)⁻¹ =
        ⟨0, form c (MV i) (MV j) - form c (MV j) (MV i)⟩ := by
      apply Coordinates.ext (vec_mul_inv_of_vec_eq hxv)
      rw [center_mul_inv_of_vec_eq hxv, center_mul, center_mul, hptv i, hptv j]
      abel_nf
    rwa [this] at hmem
  -- Claim C: the scaled row points by arbitrary integral scalars
  have hclaimC : ∀ (r : A) (i : Fin d),
      (⟨algebraMap A K r • MV i, algebraMap A K r ^ 2 • w i⟩ : Coordinates c) ∈ R := by
    intro r i
    obtain ⟨u, u', rfl⟩ := hsum r
    set x : Coordinates c := (⟨algebraMap A K u • MV i, algebraMap A K u ^ 2 • w i⟩ :
      Coordinates c) * ⟨algebraMap A K u' • MV i, algebraMap A K u' ^ 2 • w i⟩ with hx
    have hxR : x ∈ R := R.mul_mem (hscaled u i) (hscaled u' i)
    have hz := hWmod (-(u * u' : A)) _ (hclaimA i)
    have hprod := R.mul_mem hxR hz
    have : x * ⟨0, algebraMap A K (-(u * u' : A)) • (form c (MV i) (MV i) - (2 : K) • w i)⟩ =
        ⟨algebraMap A K (↑u + ↑u') • MV i, algebraMap A K (↑u + ↑u') ^ 2 • w i⟩ := by
      rw [← eq_mul_center, hx, vec_mul, center_mul, map_add, add_smul]
      congr 1
      simp only [form_smul_left, form_smul_right]
      funext l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul]
      ring
    rwa [this] at hprod
  -- the quadratic form and the cocycle
  set q : Fin d → Fin d → Fin m → K := fun i j l =>
    if i < j then form c (MV i) (MV j) l else if i = j then w i l else 0 with hq
  have hcA : ∀ i j, ∃ b : Fin m → A, matrixVec MW (fun l => algebraMap A K (b l)) =
      fun l => form c (MV i) (MV j) l - q i j l - q j i l := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · refine ⟨0, ?_⟩
      funext l
      simp [hq, hij, not_lt.mpr hij.le, hij.ne', matrixVec]
    · obtain ⟨b, hb⟩ := (hW _).1 (hclaimA i)
      refine ⟨b, hb.symm.trans ?_⟩
      funext l
      simp only [hq, lt_irrefl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp
      ring
    · obtain ⟨b, hb⟩ := (hW _).1 (hclaimB i j)
      refine ⟨b, hb.symm.trans ?_⟩
      funext l
      simp [hq, not_lt.mpr hij.le, hij.ne', hij]
  choose cA hcA' using hcA
  have hcompat : IsQuadCompatible (fun i j l => algebraMap A K (cA i j l)) c MV MW q := by
    intro i j l
    rw [form_eq_rows MV i j l]
    have h := congrFun (hcA' i j) l
    simp only [matrixVec] at h
    rw [h]
    ring
  refine ⟨q, cA, hcompat, ?_⟩
  -- the integral points of the vector bilinear coordinate group over `A`
  let ι := Coordinates.map (c := cA) (d := fun i j l => algebraMap A K (cA i j l))
    (algebraMap A K) (fun _ _ _ => rfl)
  let φ := (Coordinates.quadMap MV MW q hcompat).comp ι
  have hφ : ∀ x : Coordinates cA, φ x =
      ⟨matrixVec MV (fun i => algebraMap A K (x.vec i)),
        matrixVec MW (fun l => algebraMap A K (x.center l)) +
          quad q (fun i => algebraMap A K (x.vec i))⟩ := fun _ => rfl
  let S' : Subgroup (Coordinates cA) := R.comap φ
  have hgen1 : ∀ (r : A) (i : Fin d), (⟨Pi.single i r, 0⟩ : Coordinates cA) ∈ S' := by
    intro r i
    change φ _ ∈ R
    rw [hφ]
    have hs : (fun i' => algebraMap A K ((Pi.single i r : Fin d → A) i')) =
        algebraMap A K r • Pi.single i 1 := by
      funext i'
      by_cases h : i' = i
      · subst h; simp
      · simp [h]
    have hq' : q i i = w i := by
      funext l
      simp [hq]
    simp only [hs, matrixVec_smul', matrixVec_single, quad_smul_single, hq', Pi.zero_apply,
      map_zero]
    have h0 : matrixVec MW (fun _ : Fin m => (0 : K)) = 0 := by
      funext l
      simp [matrixVec]
    rw [h0, zero_add]
    exact hclaimC r i
  have hgen2 : ∀ b : Fin m → A, (⟨0, b⟩ : Coordinates cA) ∈ S' := by
    intro b
    change φ _ ∈ R
    rw [hφ]
    have h0 : (fun i => algebraMap A K ((0 : Fin d → A) i)) = 0 := by
      funext i
      simp
    rw [h0, matrixVec_zero]
    have hq0 : quad q (0 : Fin d → K) = 0 := form_zero_left _ _
    rw [hq0, add_zero]
    exact (hW _).2 ⟨b, rfl⟩
  have hall : ∀ x : Coordinates cA, x ∈ S' := by
    intro x
    have hstep : ∀ s : Finset (Fin d), ∃ y : Fin m → A,
        (⟨∑ i ∈ s, Pi.single i (x.vec i), y⟩ : Coordinates cA) ∈ S' := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨0, ?_⟩
        rw [Finset.sum_empty]
        exact S'.one_mem
      | insert k s hk ih =>
        obtain ⟨y, hy⟩ := ih
        refine ⟨y + 0 + form cA (∑ i ∈ s, Pi.single i (x.vec i)) (Pi.single k (x.vec k)), ?_⟩
        have hm := S'.mul_mem hy (hgen1 (x.vec k) k)
        have : (⟨∑ i ∈ insert k s, Pi.single i (x.vec i),
            y + 0 + form cA (∑ i ∈ s, Pi.single i (x.vec i)) (Pi.single k (x.vec k))⟩ :
              Coordinates cA) =
            ⟨∑ i ∈ s, Pi.single i (x.vec i), y⟩ * ⟨Pi.single k (x.vec k), 0⟩ := by
          ext l
          · simp [Finset.sum_insert hk, add_comm]
          · simp
        rw [this]
        exact hm
    obtain ⟨y, hy⟩ := hstep Finset.univ
    have hsum' : ∑ i, Pi.single i (x.vec i) = x.vec := Finset.univ_sum_single x.vec
    rw [hsum'] at hy
    have hm := S'.mul_mem hy (hgen2 (x.center - y))
    have : x = (⟨x.vec, y⟩ : Coordinates cA) * ⟨0, x.center - y⟩ := by
      ext l
      · simp
      · simp
    rw [this]
    exact hm
  intro p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := hV p hp
    have hz : φ ⟨a, 0⟩ ∈ R := hall ⟨a, 0⟩
    rw [hφ] at hz
    have h0 : matrixVec MW (fun l => algebraMap A K ((0 : Fin m → A) l)) = 0 := by
      funext l
      simp [matrixVec]
    simp only [h0, zero_add] at hz
    have hzv : p.vec = (⟨matrixVec MV (fun i => algebraMap A K (a i)),
        quad q (fun i => algebraMap A K (a i))⟩ : Coordinates c).vec := ha
    have hmem := R.mul_mem hp (R.inv_mem hz)
    have : p * (⟨matrixVec MV (fun i => algebraMap A K (a i)),
        quad q (fun i => algebraMap A K (a i))⟩ : Coordinates c)⁻¹ =
        ⟨0, p.center - quad q (fun i => algebraMap A K (a i))⟩ :=
      Coordinates.ext (vec_mul_inv_of_vec_eq hzv) (center_mul_inv_of_vec_eq hzv)
    rw [this] at hmem
    obtain ⟨b, hb⟩ := (hW _).1 hmem
    refine ⟨a, b, ha, ?_⟩
    rw [← hb]
    abel
  · rintro ⟨a, b, ha, hb⟩
    have hz : φ ⟨a, b⟩ ∈ R := hall ⟨a, b⟩
    rw [hφ] at hz
    have : p = ⟨matrixVec MV (fun i => algebraMap A K (a i)),
        matrixVec MW (fun l => algebraMap A K (b l)) + quad q (fun i => algebraMap A K (a i))⟩ :=
      Coordinates.ext ha hb
    rw [this]
    exact hz

end NormalForm

section ResidueUnits

variable {A : Type*} [CommRing A] [IsLocalRing A] [Infinite (IsLocalRing.ResidueField A)]

/-- Over a local ring with infinite residue field every element is a sum of two units. -/
theorem exists_units_add (a : A) : ∃ u u' : Aˣ, a = u + u' := by
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    ({0, IsLocalRing.residue A a} : Finset (IsLocalRing.ResidueField A))
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have hx : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp hy.1
  have hax : IsUnit (a - x) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
    exact fun h => hy.2 h.symm
  exact ⟨hax.unit, hx.unit, by simp⟩

/-- Over a local ring with infinite residue field there is a unit `u` with `1 - u` a unit. -/
theorem exists_unit_isUnit_one_sub : ∃ u : Aˣ, IsUnit (1 - (u : A)) := by
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    ({0, 1} : Finset (IsLocalRing.ResidueField A))
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have hx : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp hy.1
  refine ⟨hx.unit, ?_⟩
  rw [IsUnit.unit_spec, ← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_one, sub_ne_zero]
  exact fun h => hy.2 h.symm

end ResidueUnits

end Langlands.GroupScheme.VectorBilinearCoordinate
