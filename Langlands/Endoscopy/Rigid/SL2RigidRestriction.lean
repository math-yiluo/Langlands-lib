import Langlands.Endoscopy.Rigid.SL2Statement
import Langlands.Endoscopy.Rigid.SplitTorusVanishingProof
import Langlands.Endoscopy.Rigid.SL2PairingCohomology
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof
import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Rigid cocycles of `SL₂`: the restriction to `u`

For a rigid cocycle `z` of the canonical extension `W` with values in `SL₂(K)` and `Z = μ₂`,
the restriction of `z` to `u` is a Galois-equivariant algebraic homomorphism `u → μ₂`. Two
such restrictions that are both non-trivial coincide. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open Matrix TwistedConjugacy

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Center

/-- The scalar `r = ±1` of a central element `r · 1` of `SL₂(K)`. -/
def centerScalar : (center : Subgroup (SpecialLinearGroup (Fin 2) K)) →* Kˣ :=
  (rootsOfUnity (Fintype.card (Fin 2)) K).subtype.comp
    (SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)).toMonoidHom

theorem centerScalar_val (g : (center : Subgroup (SpecialLinearGroup (Fin 2) K))) :
    ((centerScalar g : Kˣ) : K) = (g : SpecialLinearGroup (Fin 2) K) 0 0 := by
  simp [centerScalar, SpecialLinearGroup.center_equiv_rootsOfUnity'_apply]

theorem centerScalar_injective : Function.Injective (centerScalar (K := K)) :=
  Subtype.val_injective.comp (MulEquiv.injective _)

theorem centerScalar_sq (g : (center : Subgroup (SpecialLinearGroup (Fin 2) K))) :
    centerScalar g ^ 2 = 1 := by
  have h := (SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2) g).property
  rw [mem_rootsOfUnity] at h
  calc centerScalar g ^ 2 = centerScalar g ^ Fintype.card (Fin 2) := by rw [Fintype.card_fin]
    _ = 1 := h

theorem apply_eq_self_of_sq_eq_one (σ : K ≃ₐ[F] K) {x : K} (hx : x ^ 2 = 1) : σ x = x := by
  rcases (mul_self_eq_one_iff (a := x)).mp (by rw [← sq]; exact hx) with rfl | rfl
  · exact map_one σ
  · rw [map_neg, map_one]

theorem units_smul_eq_self (σ : K ≃ₐ[F] K) {x : Kˣ} (hx : x ^ 2 = 1) : σ • x = x := by
  refine Units.ext ?_
  change σ (x : K) = x
  exact apply_eq_self_of_sq_eq_one σ (by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one])

/-- The Galois group fixes the central elements `±1` of `SL₂(K)`. -/
theorem smul_eq_self_of_mem_center (σ : K ≃ₐ[F] K) {g : SpecialLinearGroup (Fin 2) K}
    (hg : g ∈ center) : σ • g = g := by
  obtain ⟨r, hr, hg'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  rw [Fintype.card_fin] at hr
  ext i j
  rw [smul_apply, ← hg', scalar_apply, diagonal_apply]
  split_ifs
  · exact apply_eq_self_of_sq_eq_one σ hr
  · exact map_zero σ

theorem smul_mem_center (σ : K ≃ₐ[F] K) (g : SpecialLinearGroup (Fin 2) K) (hg : g ∈ center) :
    σ • g ∈ center := by
  rw [smul_eq_self_of_mem_center σ hg]
  exact hg

end Center

section Levels

variable [IsGalois F K]

theorem levelCharacter_mk (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) (f : levelR i) :
    levelCharacter i a ha (QuotientGroup.mk f) = ∏ x : i.Quot, f.val x ^ a := rfl

theorem levelCharacter_eq_one_of_dvd (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (h : (i.order : ℕ) ∣ a) : levelCharacter i a ha = 1 := by
  refine MonoidHom.ext fun y => ?_
  induction y using QuotientGroup.induction_on with
  | H f =>
    rw [levelCharacter_mk, MonoidHom.one_apply]
    obtain ⟨k, rfl⟩ := h
    exact Finset.prod_eq_one fun x _ => by rw [pow_mul, f.property x, one_pow]

/-- If `n ∣ 2a₁`, `n ∤ a₁`, `n ∣ 2a₂` and `n ∤ a₂`, then `a₁ ≡ a₂ ≡ n/2 (mod n)`. -/
theorem mod_eq_of_dvd_mul_two {n a₁ a₂ : ℕ} (h₁ : n ∣ a₁ * 2) (h₁' : ¬ n ∣ a₁)
    (h₂ : n ∣ a₂ * 2) (h₂' : ¬ n ∣ a₂) : a₁ % n = a₂ % n := by
  have key : ∀ a, n ∣ a * 2 → ¬ n ∣ a → ∃ r, a * 2 = 2 * (n * r) + n := by
    intro a ⟨q, hq⟩ hna
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine absurd ⟨r, ?_⟩ hna
      have h2 : a * 2 = n * r * 2 := by rw [hq, hr]; ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) h2
    · exact ⟨r, by rw [hq, hr]; ring⟩
  obtain ⟨r₁, hr₁⟩ := key a₁ h₁ h₁'
  obtain ⟨r₂, hr₂⟩ := key a₂ h₂ h₂'
  generalize hN₁ : n * r₁ = N₁ at hr₁
  generalize hN₂ : n * r₂ = N₂ at hr₂
  have e₁ : a₁ = (a₁ - N₁) + n * r₁ := by omega
  have e₂ : a₂ = (a₁ - N₁) + n * r₂ := by omega
  rw [e₁, e₂, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

variable [IsSepClosed K] [CharZero K]

open Classical in
/-- Two invariant characters `a₁ N_{E/F}`, `a₂ N_{E/F}` of `u_{E/F,n}` with values in `μ₂` that
are both non-trivial are equal. -/
theorem levelCharacter_eq_of_sq (j : Level F K) {a₁ a₂ : ℕ}
    (h₁ : (j.order : ℕ) ∣ a₁ * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (h₂ : (j.order : ℕ) ∣ a₂ * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (hsq₁ : ∀ y, levelCharacter j a₁ h₁ y ^ 2 = 1) (hsq₂ : ∀ y, levelCharacter j a₂ h₂ y ^ 2 = 1)
    (hne₁ : levelCharacter j a₁ h₁ ≠ 1) (hne₂ : levelCharacter j a₂ h₂ ≠ 1) :
    levelCharacter j a₁ h₁ = levelCharacter j a₂ h₂ := by
  have hn : 0 < (j.order : ℕ) := j.order.pos
  have : NeZero (j.order : ℕ) := ⟨hn.ne'⟩
  have : NeZero ((j.order : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (j.order : ℕ)
  let z₀ : Kˣ := (hζ₀.isUnit hn.ne').unit
  have hz₀ : IsPrimitiveRoot z₀ (j.order : ℕ) := IsPrimitiveRoot.coe_units_iff.mp hζ₀
  have hval : ∀ a ha, levelCharacter j a ha
      (QuotientGroup.mk (SplitTorusVanishing.singleR j 1 z₀ hz₀.pow_eq_one)) = z₀ ^ a := by
    intro a ha
    rw [levelCharacter_mk]
    change ∏ x : j.Quot, (Pi.mulSingle (1 : j.Quot) z₀ : j.Quot → Kˣ) x ^ a = z₀ ^ a
    rw [Finset.prod_pow, Finset.prod_pi_mulSingle']
    simp
  have hdvd : ∀ a ha, (∀ y, levelCharacter j a ha y ^ 2 = 1) → (j.order : ℕ) ∣ a * 2 := by
    intro a ha hsq
    have h := hsq (QuotientGroup.mk (SplitTorusVanishing.singleR j 1 z₀ hz₀.pow_eq_one))
    rw [hval, ← pow_mul] at h
    exact hz₀.dvd_of_pow_eq_one _ h
  have hndvd : ∀ a ha, levelCharacter j a ha ≠ 1 → ¬ (j.order : ℕ) ∣ a := fun a ha hne hd =>
    hne (levelCharacter_eq_one_of_dvd j a ha hd)
  have hmod := mod_eq_of_dvd_mul_two (hdvd _ _ hsq₁) (hndvd _ _ hne₁) (hdvd _ _ hsq₂)
    (hndvd _ _ hne₂)
  refine MonoidHom.ext fun y => ?_
  induction y using QuotientGroup.induction_on with
  | H f =>
    rw [levelCharacter_mk, levelCharacter_mk]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Nat.div_add_mod a₁ (j.order : ℕ), ← Nat.div_add_mod a₂ (j.order : ℕ), pow_add,
      pow_add, pow_mul, pow_mul, f.property x, one_pow, one_pow, one_mul, one_mul, hmod]

end Levels

section Restriction

variable [IsGalois F K] (W : UExtension F K)

/-- The scalar character `u → μ₂(K) ⊆ Kˣ` of the restriction of a rigid cocycle of `SL₂`. -/
def restrictScalar (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) : U F K →* Kˣ :=
  centerScalar.comp ((restrictCocycle W z).codRestrict center (restrictCocycle_mem W z))

theorem restrictScalar_val (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center)
    (x : U F K) : ((restrictScalar W z x : Kˣ) : K) = restrictCocycle W z x 0 0 :=
  centerScalar_val _

theorem restrictScalar_sq (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center)
    (x : U F K) : restrictScalar W z x ^ 2 = 1 :=
  centerScalar_sq _

theorem restrictCocycle_eq_iff (z₁ z₂ : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) :
    restrictCocycle W z₁ = restrictCocycle W z₂ ↔ restrictScalar W z₁ = restrictScalar W z₂ := by
  constructor
  · intro h
    exact MonoidHom.ext fun x => congrArg centerScalar (Subtype.ext (DFunLike.congr_fun h x))
  · intro h
    exact MonoidHom.ext fun x => congrArg Subtype.val
      (centerScalar_injective (DFunLike.congr_fun h x))

theorem restrictCocycle_eq_one_iff (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) :
    restrictCocycle W z = 1 ↔ restrictScalar W z = 1 := by
  constructor
  · intro h
    refine MonoidHom.ext fun x => ?_
    have hx : (restrictCocycle W z).codRestrict center (restrictCocycle_mem W z) x = 1 :=
      Subtype.ext (DFunLike.congr_fun h x)
    change centerScalar _ = 1
    rw [hx, map_one]
  · intro h
    refine MonoidHom.ext fun x => ?_
    exact congrArg Subtype.val
      (centerScalar_injective ((DFunLike.congr_fun h x).trans (map_one centerScalar).symm))

variable [IsSepClosed K] [CharZero K]

/-- The scalar character of the restriction of a rigid cocycle is an invariant character
`a · N_{E/F}` of every level `(E/F, n)` above a level through which the restriction factors. -/
theorem exists_levelCharacter
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) {i j : Level F K} (hij : i ≤ j)
    {ψ : LevelU i →* SpecialLinearGroup (Fin 2) K} (hψ : restrictCocycle W z = ψ.comp (levelProj i)) :
    ∃ (a : ℕ) (ha : (j.order : ℕ) ∣ a * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      ∀ x, restrictScalar W z x = levelCharacter j a ha (levelProj j x) := by
  have hmem : ∀ y : LevelU j, ψ (transitionU hij y) ∈ center := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj j y
    rw [← levelProj_eq_transitionU]
    have h := restrictCocycle_mem W z x
    rw [hψ] at h
    exact h
  let χ : LevelU j →* Kˣ := centerScalar.comp ((ψ.comp (transitionU hij)).codRestrict center hmem)
  have hχ : ∀ x, χ (levelProj j x) = restrictScalar W z x := by
    intro x
    refine congrArg centerScalar (Subtype.ext ?_)
    change ψ (transitionU hij (levelProj j x)) = restrictCocycle W z x
    rw [← levelProj_eq_transitionU, hψ]
    rfl
  obtain ⟨a, ha, hχa⟩ := SplitTorusVanishing.eq_levelCharacter j χ (fun σ x => by
    have e : σ • levelProj j x = levelProj j (σ • x) := rfl
    rw [e, hχ, hχ]
    have h1 : restrictScalar W z (σ • x) = restrictScalar W z x := by
      refine congrArg centerScalar (Subtype.ext ?_)
      change restrictCocycle W z (σ • x) = restrictCocycle W z x
      rw [restrictCocycle_smul W le_rfl smul_mem_center,
        smul_eq_self_of_mem_center σ (restrictCocycle_mem W z x)]
    rw [h1, units_smul_eq_self σ (restrictScalar_sq W z x)])
  exact ⟨a, ha, fun x => by rw [← hχ, hχa]⟩

/-- **Non-trivial restrictions coincide.** Two rigid cocycles of `SL₂` whose restrictions to `u`
are both non-trivial have the same restriction. -/
theorem restrictCocycle_eq_of_ne_one
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {z₁ z₂ : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center}
    (h₁ : restrictCocycle W z₁ ≠ 1) (h₂ : restrictCocycle W z₂ ≠ 1) :
    restrictCocycle W z₁ = restrictCocycle W z₂ := by
  obtain ⟨i₁, ψ₁, hψ₁⟩ := isAlgebraicHom_restrictCocycle W z₁
  obtain ⟨i₂, ψ₂, hψ₂⟩ := isAlgebraicHom_restrictCocycle W z₂
  obtain ⟨a₁, ha₁, e₁⟩ := exists_levelCharacter W hsurj z₁ (Level.le_sup_left i₁ i₂) hψ₁
  obtain ⟨a₂, ha₂, e₂⟩ := exists_levelCharacter W hsurj z₂ (Level.le_sup_right i₁ i₂) hψ₂
  have hsq : ∀ (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) (a : ℕ) ha,
      (∀ x, restrictScalar W z x = levelCharacter (i₁.sup i₂) a ha (levelProj _ x)) →
        ∀ y, levelCharacter (i₁.sup i₂) a ha y ^ 2 = 1 := by
    intro z a ha e y
    obtain ⟨x, rfl⟩ := hsurj _ y
    rw [← e]
    exact restrictScalar_sq W z x
  have hne : ∀ (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) (a : ℕ) ha,
      (∀ x, restrictScalar W z x = levelCharacter (i₁.sup i₂) a ha (levelProj _ x)) →
        restrictCocycle W z ≠ 1 → levelCharacter (i₁.sup i₂) a ha ≠ 1 := by
    intro z a ha e hz h
    apply hz
    rw [restrictCocycle_eq_one_iff]
    exact MonoidHom.ext fun x => by rw [e, h]; rfl
  rw [restrictCocycle_eq_iff]
  have h := levelCharacter_eq_of_sq _ ha₁ ha₂ (hsq z₁ a₁ ha₁ e₁) (hsq z₂ a₂ ha₂ e₂)
    (hne _ _ _ e₁ h₁) (hne _ _ _ e₂ h₂)
  exact MonoidHom.ext fun x => by rw [e₁, e₂, h]

end Restriction

section Vectors

/-- `a₀ b₁ - a₁ b₀`, which vanishes exactly when `a, b ∈ K²` are linearly dependent. -/
def cross (a b : Fin 2 → K) : K := a 0 * b 1 - a 1 * b 0

theorem cross_mulVec (X : Matrix (Fin 2) (Fin 2) K) (p q : Fin 2 → K) :
    cross (X *ᵥ p) (X *ᵥ q) = X.det * cross p q := by
  simp only [cross, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem eq_smul_of_cross_eq_zero {a b : Fin 2 → K} {m : Fin 2} (ha : a m ≠ 0)
    (h : cross a b = 0) : b = (b m / a m) • a := by
  unfold cross at h
  funext i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ha]
  fin_cases m <;> fin_cases i <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]) <;>
    first | linear_combination h | linear_combination -h

theorem mulVec_map_apply (σ : K ≃ₐ[F] K) (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    M.map σ *ᵥ (fun i => σ (v i)) = fun i => σ ((M *ᵥ v) i) := by
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, map_add, map_mul]

theorem isLocallyConstant_apply_galois [IsGalois F K] (a : K) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ a := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := (stabilizer_isOpen_of_isIntegral (K := F) a).preimage
    (show Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hs : σ ∈ (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) ⁻¹'
      (MulAction.stabilizer (K ≃ₐ[F] K) a : Set (K ≃ₐ[F] K)) := by simp
  filter_upwards [ho.mem_nhds hs] with τ ht
  exact σ.symm_apply_eq.mp ht

/-- The Galois action on `SL₂(K)` is locally constant in `σ`. -/
theorem isLocallyConstant_smul [IsGalois F K] (g : SpecialLinearGroup (Fin 2) K) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g := by
  have h : IsLocallyConstant fun σ : K ≃ₐ[F] K =>
      (fun i j => σ ((g : Matrix (Fin 2) (Fin 2) K) i j) : Fin 2 → Fin 2 → K) := by
    have h00 := isLocallyConstant_apply_galois (F := F) ((g : Matrix (Fin 2) (Fin 2) K) 0 0)
    have h01 := isLocallyConstant_apply_galois (F := F) ((g : Matrix (Fin 2) (Fin 2) K) 0 1)
    have h10 := isLocallyConstant_apply_galois (F := F) ((g : Matrix (Fin 2) (Fin 2) K) 1 0)
    have h11 := isLocallyConstant_apply_galois (F := F) ((g : Matrix (Fin 2) (Fin 2) K) 1 1)
    have e : (fun σ : K ≃ₐ[F] K =>
        (fun i j => σ ((g : Matrix (Fin 2) (Fin 2) K) i j) : Fin 2 → Fin 2 → K)) =
        fun σ => ![![σ (g 0 0), σ (g 0 1)], ![σ (g 1 0), σ (g 1 1)]] := by
      funext σ i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact IsLocallyConstant.comp₂ (IsLocallyConstant.comp₂ h00 h01 fun a b => ![a, b])
      (IsLocallyConstant.comp₂ h10 h11 fun a b => ![a, b]) fun r s => ![r, s]
  refine IsLocallyConstant.desc _ (fun g : SpecialLinearGroup (Fin 2) K =>
    ((g : Matrix (Fin 2) (Fin 2) K) : Fin 2 → Fin 2 → K)) h ?_
  intro g₁ g₂ hg
  exact Subtype.ext hg

/-- The matrix unit `E₀₀`. -/
def unitMatrix : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]

theorem unitMatrix_map (σ : K ≃ₐ[F] K) : (unitMatrix (K := K)).map σ = unitMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitMatrix]

theorem det_unitMatrix : (unitMatrix (K := K)).det = 0 := by
  simp [unitMatrix, det_fin_two]

theorem unitMatrix_ne_zero : (unitMatrix (K := K)) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [unitMatrix] at this

end Vectors

section Twisted

variable [IsGalois F K] {W : UExtension F K}

/-- Hilbert's Theorem 90 for `SL₂` in the form used by
`rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one`. -/
theorem sl2_hilbert90 (c : (K ≃ₐ[F] K) → SpecialLinearGroup (Fin 2) K)
    (hc : IsLocallyConstant c) (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) :
    ∃ a : SpecialLinearGroup (Fin 2) K, ∀ σ, c σ = a * σ • a⁻¹ := by
  obtain ⟨a, ha⟩ := Langlands.LinearAlgebra.SpecialLinearGalois.exists_coboundary c hc
    (fun σ τ => by rw [hcoc, Matrix.SpecialLinearGroup.coe_mul]; rfl)
  exact ⟨a, ha⟩

/-- The twisted-fixed condition multiplied out: `z(w) · w(X) = X · z(w)`. -/
theorem mul_map_eq_of_mem_twistedFixed {z : Cocycle W.carrier (SpecialLinearGroup (Fin 2) K)}
    {X : Matrix (Fin 2) (Fin 2) K} (hX : X ∈ twistedFixed W z) (w : W.carrier) :
    (z.val w : Matrix (Fin 2) (Fin 2) K) * X.map (W.proj w) =
      X * (z.val w : Matrix (Fin 2) (Fin 2) K) := by
  have e : (((z.val w)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (z.val w : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc (z.val w : Matrix (Fin 2) (Fin 2) K) * X.map (W.proj w)
      = (z.val w : Matrix (Fin 2) (Fin 2) K) * X.map (W.proj w) *
          ((((z.val w)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
            (z.val w : Matrix (Fin 2) (Fin 2) K)) := by rw [e, mul_one]
    _ = X * (z.val w : Matrix (Fin 2) (Fin 2) K) := by rw [← mul_assoc, hX w]

end Twisted

section Singular

variable [IsSepClosure F K] [CharZero F] {W : UExtension F K}

/-- **A singular fixed matrix forces a trivial restriction.** If the twisted action of a rigid
cocycle `z` fixes a non-zero matrix of determinant `0`, then the restriction of `z` to `u` is
trivial: a non-zero column `y` of the matrix spans a line with `z(w) w(y) = λ(w) y`, the
function `λ : W → Kˣ` is a locally constant cocycle whose restriction to `u` is the scalar of the
restriction of `z`, and a cocycle of `W` in `𝔾_m(K)` is a coboundary. -/
theorem restrictCocycle_eq_one_of_singular
    {inv : (ProfiniteCohomology.cohomology (GaloisCohomology.unitsModule F K) 2) →
      ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hW : W.IsCanonical inv)
    (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) {X : Matrix (Fin 2) (Fin 2) K}
    (hX : X ∈ twistedFixed W z.val) (hX0 : X ≠ 0) (hdet : X.det = 0) :
    restrictCocycle W z = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i) :=
    fun i => levelProjSurjective F K i
  obtain ⟨m, k, hmk⟩ : ∃ m k, X m k ≠ 0 := by
    by_contra h
    exact hX0 (Matrix.ext fun i j => not_not.mp fun hij => h ⟨i, j, hij⟩)
  set y : Fin 2 → K := X *ᵥ Pi.single k 1 with hy
  have hyi : ∀ i, y i = X i k := fun i => by simp [y]
  have hym : y m ≠ 0 := by rw [hyi]; exact hmk
  let v : W.carrier → Fin 2 → K := fun w =>
    (z.val.val w : Matrix (Fin 2) (Fin 2) K) *ᵥ fun i => W.proj w (y i)
  have hv : ∀ w, v w = X *ᵥ ((z.val.val w : Matrix (Fin 2) (Fin 2) K) *ᵥ Pi.single k 1) := by
    intro w
    have h1 : (fun i => W.proj w (y i)) = X.map (W.proj w) *ᵥ Pi.single k 1 := by
      funext i
      simp [hyi]
    change (z.val.val w : Matrix (Fin 2) (Fin 2) K) *ᵥ (fun i => W.proj w (y i)) = _
    rw [h1, mulVec_mulVec, mul_map_eq_of_mem_twistedFixed hX w, ← mulVec_mulVec]
  let l : W.carrier → K := fun w => v w m / y m
  have hl : ∀ w, v w = l w • y := fun w => by
    apply eq_smul_of_cross_eq_zero hym
    rw [hv w, hy, cross_mulVec, hdet, zero_mul]
  have hl0 : ∀ w, l w ≠ 0 := by
    intro w h0
    have h1 : v w = 0 := by rw [hl w, h0, zero_smul]
    have h2 : (((z.val.val w)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *ᵥ
        v w = fun i => W.proj w (y i) := by
      change _ *ᵥ ((z.val.val w : Matrix (Fin 2) (Fin 2) K) *ᵥ fun i => W.proj w (y i)) = _
      rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec]
    rw [h1, mulVec_zero] at h2
    have h3 := congrFun h2 m
    exact hym (by simpa using h3.symm)
  have hcoc : ∀ w₁ w₂, l (w₁ * w₂) = l w₁ * W.proj w₁ (l w₂) := by
    intro w₁ w₂
    have hz : (z.val.val (w₁ * w₂) : Matrix (Fin 2) (Fin 2) K) =
        (z.val.val w₁ : Matrix (Fin 2) (Fin 2) K) *
          (z.val.val w₂ : Matrix (Fin 2) (Fin 2) K).map (W.proj w₁) := by
      rw [z.val.property w₁ w₂, Matrix.SpecialLinearGroup.coe_mul]
      rfl
    have e1 : (fun i => W.proj (w₁ * w₂) (y i)) =
        fun i => W.proj w₁ ((fun j => W.proj w₂ (y j)) i) := by
      funext i
      rw [map_mul]
      rfl
    have e2 : (z.val.val w₂ : Matrix (Fin 2) (Fin 2) K).map (W.proj w₁) *ᵥ
        (fun i => W.proj w₁ ((fun j => W.proj w₂ (y j)) i)) =
          W.proj w₁ (l w₂) • fun i => W.proj w₁ (y i) := by
      rw [mulVec_map_apply]
      funext i
      change W.proj w₁ (v w₂ i) = _
      rw [hl w₂, Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul]
    have hvv : v (w₁ * w₂) = (W.proj w₁ (l w₂) * l w₁) • y := by
      change (z.val.val (w₁ * w₂) : Matrix (Fin 2) (Fin 2) K) *ᵥ
        (fun i => W.proj (w₁ * w₂) (y i)) = _
      rw [hz, e1, ← mulVec_mulVec, e2, mulVec_smul]
      change W.proj w₁ (l w₂) • v w₁ = _
      rw [hl w₁, smul_smul]
    have h := congrFun ((hl (w₁ * w₂)).symm.trans hvv) m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [mul_right_cancel₀ hym h, mul_comm]
  have hlc : IsLocallyConstant l := by
    have hval : l = fun w => ((z.val.val w : Matrix (Fin 2) (Fin 2) K) m 0 * W.proj w (y 0) +
        (z.val.val w : Matrix (Fin 2) (Fin 2) K) m 1 * W.proj w (y 1)) / y m := by
      funext w
      simp only [l, v, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval]
    have hσ : ∀ a : K, IsLocallyConstant fun w : W.carrier => W.proj w a := fun a =>
      (isLocallyConstant_apply_galois a).comp_continuous W.continuous_proj
    have hent : ∀ i j, IsLocallyConstant fun w =>
        (z.val.val w : Matrix (Fin 2) (Fin 2) K) i j := fun i j =>
      z.property.1.comp fun g => (g : Matrix (Fin 2) (Fin 2) K) i j
    exact ((((hent m 0).mul (hσ _)).add ((hent m 1).mul (hσ _)))).comp fun t => t / y m
  let c : Cocycle W.carrier Kˣ := ⟨fun w => Units.mk0 (l w) (hl0 w), fun w₁ w₂ => Units.ext (by
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, hcoc]
    rfl)⟩
  have hc : IsLocallyConstant c.val :=
    IsLocallyConstant.desc _ Units.val hlc Units.val_injective
  obtain ⟨i, ψ, hψ⟩ := isAlgebraicHom_restrictCocycle W z
  obtain ⟨a, ha, hres⟩ := exists_levelCharacter W hsurj z (le_refl i) hψ
  have hcu : ∀ x, c.val (W.incl x) = restrictScalar W z x := by
    intro x
    apply Units.ext
    change l (W.incl x) = _
    rw [restrictScalar_val]
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (restrictCocycle_mem W z x)
    have hvx : v (W.incl x) = r • y := by
      change (z.val.val (W.incl x) : Matrix (Fin 2) (Fin 2) K) *ᵥ
        (fun i => W.proj (W.incl x) (y i)) = _
      have hp : (fun i => W.proj (W.incl x) (y i)) = y := by
        funext i
        rw [W.proj_incl]
        rfl
      rw [hp]
      change ((restrictCocycle W z x : SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) *ᵥ y = _
      rw [← hr]
      funext i
      rw [scalar_apply, mulVec_diagonal]
      rfl
    change v (W.incl x) m / y m = _
    rw [hvx, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hym, mul_one, ← hr]
    simp
  obtain ⟨b, hb⟩ := SplitTorusVanishing.gm_coboundary hinv W hW c hc i (levelCharacter i a ha)
    (fun x => by rw [hcu, hres])
  rw [restrictCocycle_eq_one_iff]
  refine MonoidHom.ext fun x => ?_
  rw [← hcu, hb, MonoidHom.one_apply, UExtension.smul_def, W.proj_incl, one_smul, inv_mul_cancel]

/-- A rigid cocycle of `SL₂` whose twisted action fixes a non-zero singular matrix has the
trivial class. -/
theorem rigidH1_mk_eq_trivial_of_singular
    {inv : (ProfiniteCohomology.cohomology (GaloisCohomology.unitsModule F K) 2) →
      ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hW : W.IsCanonical inv)
    (z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center) {X : Matrix (Fin 2) (Fin 2) K}
    (hX : X ∈ twistedFixed W z.val) (hX0 : X ≠ 0) (hdet : X.det = 0) :
    RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W (SpecialLinearGroup (Fin 2) K) center) :=
  rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one W sl2_hilbert90 z
    (restrictCocycle_eq_one_of_singular hinv hW z hX hX0 hdet)

end Singular

section Trivial

variable [IsGalois F K] {W : UExtension F K}

/-- **The trivial class has a singular fixed matrix.** If `z(w) = a · w(a)⁻¹`, the twisted
action fixes `a E₀₀ a⁻¹`, a non-zero matrix of determinant `0`. -/
theorem exists_singular_of_rigidH1_mk_eq_trivial
    {z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center}
    (h : RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W (SpecialLinearGroup (Fin 2) K) center)) :
    ∃ X ∈ twistedFixed W z.val, X ≠ 0 ∧ X.det = 0 := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  have hz : ∀ w, z.val.val w = a * (w • a)⁻¹ := by
    intro w
    have h1 : (1 : SpecialLinearGroup (Fin 2) K) = a⁻¹ * z.val.val w * w • a := ha w
    calc z.val.val w = a * (a⁻¹ * z.val.val w * w • a) * (w • a)⁻¹ := by group
      _ = a * (w • a)⁻¹ := by rw [← h1, mul_one]
  have hinv : ∀ g : SpecialLinearGroup (Fin 2) K, ∀ M : Matrix (Fin 2) (Fin 2) K,
      ((g⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((g : Matrix (Fin 2) (Fin 2) K) * M) = M := by
    intro g M
    rw [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  refine ⟨(a : Matrix (Fin 2) (Fin 2) K) * unitMatrix *
    ((a⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K), ?_, ?_, ?_⟩
  · intro w
    have hmap : ((a : Matrix (Fin 2) (Fin 2) K) * unitMatrix *
        ((a⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).map (W.proj w) =
        ((w • a : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * unitMatrix *
          (((w • a)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
      rw [Matrix.map_mul, Matrix.map_mul, unitMatrix_map, ← smul_inv']
      rfl
    rw [hmap, hz w, _root_.mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    simp only [mul_assoc]
    rw [hinv (w • a)]
    congr 1
    rw [hinv (w • a)]
  · intro h0
    apply unitMatrix_ne_zero (K := K)
    have := congrArg (fun M => ((a⁻¹ : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) * M * (a : Matrix (Fin 2) (Fin 2) K)) h0
    simp only [mul_zero, zero_mul] at this
    rw [← this, mul_assoc, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul a⁻¹ a, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, mul_one, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  · rw [det_mul, det_mul, det_unitMatrix, mul_zero, zero_mul]

end Trivial

end Langlands.Endoscopy.Rigid.SL2
