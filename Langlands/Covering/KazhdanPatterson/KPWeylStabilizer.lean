import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.TorusRadical
import Langlands.Group.GL.UpperCorrectionHaar
import Langlands.Group.Center.CommGroup

/-! # Weyl stabilizers of central characters of the covered diagonal torus

For a cover of `GL_r` whose cocycle restricts to the Kazhdan–Patterson pairing on the diagonal
torus, conjugation by a lift of the permutation matrix of `w` sends the section at `diag(t)^n`
to the section at `diag(t ∘ w)^n`. Consequently the Weyl twist of a character `ω` of the centre
of the covered torus is determined on these sections by the coordinate characters
`μ_i(a) = ω(s(diag(1, …, a, …, 1)^n))`, and, when the left radical of the symbol is the group
of `n`-th powers, `ʷω = ω` holds exactly when `μ_{w i} = μ_i` for every `i`. -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

section Algebra

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Powers of the section of a central extension. -/
theorem sectionMap_pow (u : GeneralLinear r F) (k : ℕ) :
    sectionMap σ u ^ k =
      inl σ (∏ j ∈ Finset.range k, σ (u ^ j, u)) * sectionMap σ (u ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, one_mul]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc, NormalizedTwoCocycle.Extension.sectionMap_mul, ← mul_assoc,
      ← map_mul, Finset.prod_range_succ, pow_succ]

/-- Conjugating the diagonal matrix of `t` by the permutation matrix of `w`. -/
theorem permutation_inv_mul_diagonalUnits_mul (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) :
    (GeneralLinear.permutation r F w)⁻¹ * diagonalUnits t * GeneralLinear.permutation r F w =
      diagonalUnits (t ∘ w) := by
  apply Units.ext
  rw [GeneralLinear.permutation_inv_conj_diagonal F w (GeneralLinear.Iwasawa.diagonalUnits_val t),
    GeneralLinear.Iwasawa.diagonalUnits_val]
  rfl

variable (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- On tuples supported in one common coordinate, only the determinant part of the
Kazhdan–Patterson pairing survives. -/
theorem torusPairing_mulSingle_mulSingle (i : Fin r) (a b : Fˣ) :
    torusPairing H c (Pi.mulSingle i a) (Pi.mulSingle i b) = H a b ^ c := by
  rw [torusPairing_apply, Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle']
  have h : (∏ ij ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2),
      H ((Pi.mulSingle i a : Fin r → Fˣ) ij.1) ((Pi.mulSingle i b : Fin r → Fˣ) ij.2)) = 1 := by
    apply Finset.prod_eq_one
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    by_cases h1 : ij.1 = i
    · have h2 : ij.2 ≠ i := fun h2 => by
        rw [h1, h2] at hlt
        exact lt_irrefl _ hlt
      rw [Pi.mulSingle_eq_of_ne h2, map_one]
    · rw [Pi.mulSingle_eq_of_ne h1, map_one, MonoidHom.one_apply]
  rw [h, one_mul]

variable (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hA hσ in
/-- Conjugation by a lift of a permutation matrix moves the section at `diag(a e_i)^n` to the
section at `diag(a e_{w⁻¹ i})^n`, with no coefficient. -/
theorem conj_sectionMap_diagonalUnits_mulSingle_pow {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) (i : Fin r) (a : Fˣ) :
    g⁻¹ * sectionMap σ (diagonalUnits (Pi.mulSingle i a ^ n)) * g =
      sectionMap σ (diagonalUnits (Pi.mulSingle (w⁻¹ i) a ^ n)) := by
  set j := w⁻¹ i
  let x := sectionMap σ (diagonalUnits (Pi.mulSingle i a))
  let y := g⁻¹ * x * g
  have hy : y.right = diagonalUnits (Pi.mulSingle j a) := by
    change projection σ (g⁻¹ * x * g) = _
    rw [map_mul, map_mul, map_inv, hg, NormalizedTwoCocycle.Extension.projection_sectionMap,
      permutation_inv_mul_diagonalUnits_mul, Pi.mulSingle_comp_equiv]
    rfl
  -- the coefficient of the `n`-th power of a single-coordinate section
  let P : Fin r → A := fun k =>
    ∏ m ∈ Finset.range n, σ (diagonalUnits (Pi.mulSingle k a) ^ m, diagonalUnits (Pi.mulSingle k a))
  have hP (k : Fin r) : P k = ∏ m ∈ Finset.range n, H (a ^ m) a ^ c := by
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← map_pow, hσ, ← Pi.mulSingle_pow, torusPairing_mulSingle_mulSingle]
  have hxn : x ^ n = inl σ (P i) * sectionMap σ (diagonalUnits (Pi.mulSingle i a ^ n)) := by
    rw [sectionMap_pow, map_pow]
  have hyn : y ^ n = inl σ (P j) * sectionMap σ (diagonalUnits (Pi.mulSingle j a ^ n)) := by
    have hy' : y = inl σ y.left * sectionMap σ (diagonalUnits (Pi.mulSingle j a)) := by
      rw [← hy]
      exact (NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ y).symm
    have hcomm : Commute (inl σ y.left) (sectionMap σ (diagonalUnits (Pi.mulSingle j a))) :=
      (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center σ y.left) _).symm
    rw [hy', hcomm.mul_pow, ← map_pow, hA, map_one, one_mul, sectionMap_pow, map_pow]
  have hconj : y ^ n = g⁻¹ * x ^ n * g := by
    have h := conj_pow (a := g⁻¹) (b := x) (i := n)
    simpa only [inv_inv] using h
  have hcen (b : A) (z : σ.Extension) : g⁻¹ * (inl σ b * z) * g = inl σ b * (g⁻¹ * z * g) := by
    have hb := Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center σ b) g⁻¹
    rw [← mul_assoc, hb]
    simp only [mul_assoc]
  rw [hconj, hxn, hcen, hP i, ← hP j] at hyn
  exact mul_left_cancel hyn

end Algebra

section Torus

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- Precomposition of diagonal tuples with a permutation of the coordinates. -/
def permuteCoordinates (w : Equiv.Perm (Fin r)) : (Fin r → Fˣ) →* (Fin r → Fˣ) where
  toFun t := t ∘ w
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem permuteCoordinates_apply (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) :
    permuteCoordinates w t = t ∘ w := rfl

/-- Conjugation by a lift of the permutation matrix of `w` sends the section at `diag(t)^n` to the
section at `diag(t ∘ w)^n`. -/
theorem centerCongr_torusPermutationConj_kpTorusPowerSection {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hg : projection σ g = GeneralLinear.permutation r F w)
    (t : Fin r → Fˣ) :
    Subgroup.centerCongr (torusPermutationConj σ hg) (kpTorusPowerSection σ H c n hA hσ t) =
      kpTorusPowerSection σ H c n hA hσ (t ∘ w) := by
  let := Group.Center.centerCommGroup (leviPreimage (singletons r) σ)
  have h := MonoidHom.functions_ext (Subgroup.center (leviPreimage (singletons r) σ))
    ((Subgroup.centerCongr (torusPermutationConj σ hg)).toMonoidHom.comp
      (kpTorusPowerSection σ H c n hA hσ))
    ((kpTorusPowerSection σ H c n hA hσ).comp (permuteCoordinates w)) (fun i a => by
      apply Subtype.ext
      apply Subtype.ext
      change g⁻¹ * sectionMap σ (diagonalUnits (Pi.mulSingle i a ^ n)) * g =
        sectionMap σ (diagonalUnits ((Pi.mulSingle i a ∘ w) ^ n))
      rw [Pi.mulSingle_comp_equiv]
      exact conj_sectionMap_diagonalUnits_mulSingle_pow σ H c n hA hσ hg i a)
  exact DFunLike.congr_fun h t

/-- The coordinate character `μ_i(a) = ω(s(diag(a e_i)^n))` of a character `ω` of the centre of
the covered torus. -/
def kpCoordinatePowerCharacter (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (i : Fin r) : Fˣ →* ℂˣ :=
  ω.comp ((kpTorusPowerSection σ H c n hA hσ).comp (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) i))

theorem kpCoordinatePowerCharacter_apply (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (i : Fin r) (a : Fˣ) :
    kpCoordinatePowerCharacter σ H c n hA hσ ω i a =
      ω (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i a)) := rfl

/-- The root character of `(i, j)` is the quotient of the coordinate characters. -/
theorem kpRootPowerCharacter_apply_eq_div
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) (i j : Fin r) (x : Fˣ) :
    kpRootPowerCharacter σ H c n hA hσ ω i j x =
      kpCoordinatePowerCharacter σ H c n hA hσ ω i x /
        kpCoordinatePowerCharacter σ H c n hA hσ ω j x := by
  simp only [kpRootPowerCharacter, kpRootDiagonal, kpCoordinatePowerCharacter, MonoidHom.comp_apply,
    MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, MonoidHom.mulSingle_apply,
    div_eq_mul_inv]

/-- The Weyl twist evaluated on the sections at diagonal `n`-th powers. -/
theorem kpWeylTwist_kpTorusPowerSection {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) (t : Fin r → Fˣ) :
    kpWeylTwist σ hg ω (kpTorusPowerSection σ H c n hA hσ t) =
      ω (kpTorusPowerSection σ H c n hA hσ (t ∘ w)) := by
  rw [kpWeylTwist_apply, centerCongr_torusPermutationConj_kpTorusPowerSection]

/-- A Weyl element fixing `ω` permutes the coordinate characters trivially. -/
theorem kpCoordinatePowerCharacter_eq_of_kpWeylTwist_eq {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hg : projection σ g = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (h : kpWeylTwist σ hg ω = ω) (i : Fin r) :
    kpCoordinatePowerCharacter σ H c n hA hσ ω (w i) =
      kpCoordinatePowerCharacter σ H c n hA hσ ω i := by
  refine MonoidHom.ext fun a => ?_
  have h' := DFunLike.congr_fun h (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle (w i) a))
  rw [kpWeylTwist_kpTorusPowerSection, Pi.mulSingle_comp_equiv, Equiv.symm_apply_apply] at h'
  exact h'.symm

/-- If the coordinate characters are permutation invariant, so is `ω` on the sections at
diagonal `n`-th powers. -/
theorem kpTorusPowerSection_comp_permute_eq
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) (w : Equiv.Perm (Fin r))
    (hμ : ∀ i, kpCoordinatePowerCharacter σ H c n hA hσ ω (w i) =
      kpCoordinatePowerCharacter σ H c n hA hσ ω i) (t : Fin r → Fˣ) :
    ω (kpTorusPowerSection σ H c n hA hσ (t ∘ w)) = ω (kpTorusPowerSection σ H c n hA hσ t) := by
  have h := MonoidHom.functions_ext ℂˣ
    ((ω.comp (kpTorusPowerSection σ H c n hA hσ)).comp (permuteCoordinates w))
    (ω.comp (kpTorusPowerSection σ H c n hA hσ)) (fun i a => by
      change ω (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i a ∘ w)) =
        ω (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i a))
      rw [Pi.mulSingle_comp_equiv]
      have := DFunLike.congr_fun (hμ (w.symm i)) a
      rw [Equiv.apply_symm_apply] at this
      exact this.symm)
  exact DFunLike.congr_fun h t

include hσ in
/-- A diagonal tuple whose section commutes with every diagonal section lies in the radical of
the commutator pairing. -/
theorem mem_torusRadical_of_commute (t : Fin r → Fˣ)
    (h : ∀ u : Fin r → Fˣ, sectionMap σ (diagonalUnits t) * sectionMap σ (diagonalUnits u) =
      sectionMap σ (diagonalUnits u) * sectionMap σ (diagonalUnits t)) :
    t ∈ torusRadical H c := by
  rw [mem_torusRadical_iff]
  intro u
  have h' := congrArg NormalizedTwoCocycle.Extension.left (h u)
  simp only [NormalizedTwoCocycle.Extension.mul_left, NormalizedTwoCocycle.Extension.sectionMap_left,
    NormalizedTwoCocycle.Extension.sectionMap_right, smul_one, one_mul, hσ] at h'
  rw [torusCommutatorPairing_apply, h', div_self']

include hA in
theorem pow_mem_torusRadical (u : Fin r → Fˣ) : u ^ n ∈ torusRadical H c := by
  rw [mem_torusRadical_iff]
  intro s
  rw [map_pow, MonoidHom.pow_apply, hA]

end Torus

section Center

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hA hσ in
/-- **Weyl stabilizers.** Suppose the symbol is skew and its left radical is the group of
`n`-th powers. Then `ʷω = ω` exactly when the coordinate characters satisfy `μ_{w i} = μ_i`. -/
theorem kpWeylTwist_eq_self_iff (hn : (n : F) ≠ 0) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a) {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hg : projection σ g = GeneralLinear.permutation r F w)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    kpWeylTwist σ hg ω = ω ↔ ∀ i, kpCoordinatePowerCharacter σ H c n hA hσ ω (w i) =
      kpCoordinatePowerCharacter σ H c n hA hσ ω i := by
  refine ⟨fun h i => kpCoordinatePowerCharacter_eq_of_kpWeylTwist_eq σ H c n hA hσ hg ω h i,
    fun hμ => ?_⟩
  refine MonoidHom.ext fun z => ?_
  -- the diagonal coordinates of `z`
  obtain ⟨m, hm⟩ := (z : leviPreimage (singletons r) σ).property
  set x : σ.Extension := ((z : leviPreimage (singletons r) σ) : σ.Extension)
  set t : Fin r → Fˣ := singletonLeviUnits F m
  have hxt : x.right = diagonalUnits t := by
    have h1 : diagonalUnits t = (singletons r).leviEmbedding F (singletonLevi F t) := by
      apply Units.ext
      rw [GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val,
        GeneralLinear.Iwasawa.diagonalUnits_val]
    rw [h1, GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits]
    exact hm.symm
  -- `t` lies in the radical of the commutator pairing
  have htrad : t ∈ torusRadical H c := by
    refine mem_torusRadical_of_commute σ H c hσ t fun u => ?_
    have hu : sectionMap σ (diagonalUnits u) ∈ leviPreimage (singletons r) σ := by
      refine ⟨singletonLevi F u, ?_⟩
      apply Units.ext
      rw [GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val]
      rfl
    have hc := Subgroup.mem_center_iff.mp z.property ⟨_, hu⟩
    have hc' := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul] at hc'
    have hx : x = inl σ x.left * sectionMap σ (diagonalUnits t) := by
      rw [← hxt]
      exact (NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ x).symm
    have hcen := Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center σ x.left)
    have hc'' : sectionMap σ (diagonalUnits u) * x = x * sectionMap σ (diagonalUnits u) := hc'
    rw [hx] at hc''
    have key : inl σ x.left * (sectionMap σ (diagonalUnits u) * sectionMap σ (diagonalUnits t)) =
        inl σ x.left * (sectionMap σ (diagonalUnits t) * sectionMap σ (diagonalUnits u)) := by
      calc _ = sectionMap σ (diagonalUnits u) * (inl σ x.left * sectionMap σ (diagonalUnits t)) := by
            rw [← mul_assoc, ← mul_assoc, hcen]
        _ = (inl σ x.left * sectionMap σ (diagonalUnits t)) * sectionMap σ (diagonalUnits u) :=
            hc''
        _ = _ := mul_assoc _ _ _
    exact (mul_left_cancel key).symm
  -- write `t = a · u^n` with a scalar `a`
  have hcoord := (mem_torusRadical_iff_coordinate H hskew c t).mp htrad
  have hpow (i : Fin r) : ∃ v : Fˣ, v ^ n = diagonalDeterminant t ^ (2 * c + 1) / t i :=
    (hrad _).mp (hcoord i)
  choose v hv using hpow
  set a : Fˣ := diagonalDeterminant t ^ (2 * c + 1)
  let u : Fin r → Fˣ := fun i => (v i)⁻¹
  have hta : (fun _ : Fin r => a) = t * (u ^ n)⁻¹ := by
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, u, inv_pow, inv_inv, hv i]
    rw [mul_div_cancel]
  have harad : (fun _ : Fin r => a) ∈ torusRadical H c := by
    rw [hta]
    exact mul_mem htrad (inv_mem (pow_mem_torusRadical H c n hA u))
  -- the scalar part is central in the whole cover
  set K := kpTorusPowerSection σ H c n hA hσ u
  set Z₁ := z * K⁻¹
  have hZ₁ : ((Z₁ : leviPreimage (singletons r) σ) : σ.Extension) ∈
      Subgroup.center σ.Extension := by
    refine (scalarLift_mem_center_iff σ H c hσ n hn hA _ a ?_).mpr harad
    change (x * (sectionMap σ (diagonalUnits (u ^ n)))⁻¹).right = GeneralLinear.scalar a
    rw [NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.inv_right,
      NormalizedTwoCocycle.Extension.sectionMap_right, hxt, ← map_inv, ← map_mul,
      ← diagonalUnits_const_eq_scalar, hta]
  have hfix : Subgroup.centerCongr (torusPermutationConj σ hg) Z₁ = Z₁ := by
    apply Subtype.ext
    apply Subtype.ext
    change g⁻¹ * ((Z₁ : leviPreimage (singletons r) σ) : σ.Extension) * g = _
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp hZ₁ g, ← mul_assoc, inv_mul_cancel, one_mul]
  have hz : z = Z₁ * K := by simp only [Z₁, inv_mul_cancel_right]
  calc kpWeylTwist σ hg ω z
      = ω (Subgroup.centerCongr (torusPermutationConj σ hg) (Z₁ * K)) := by
        rw [kpWeylTwist_apply, ← hz]
    _ = ω Z₁ * ω (kpTorusPowerSection σ H c n hA hσ (u ∘ w)) := by
        rw [map_mul, hfix, map_mul, centerCongr_torusPermutationConj_kpTorusPowerSection]
    _ = ω Z₁ * ω K := by rw [kpTorusPowerSection_comp_permute_eq σ H c n hA hσ ω w hμ u]
    _ = ω z := by rw [← map_mul, ← hz]

end Center

end Langlands.KazhdanPatterson
