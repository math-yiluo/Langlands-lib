import Langlands.BaseChange.RotationCosetConstantTerm
import Langlands.BaseChange.ChainCosetCompression
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-!
# Block factorization of the constant term of a rotation coset

Let `F` be a nonarchimedean local field, `C = α^e` the block shape of `GL_{e s}` repeating a
block shape `α` of `s` exactly `e` times, `I_C` its standard parahoric subgroup and `ζ` the
standard Iwahori rotation. For `φ = [K : I_C] 1_{ζ^{d s} I_C}` and a standard block parabolic
`P = L U` of shape `λ`, the double-coset expansion of the constant term `φ^P` has, for each
minimal double coset representative `w`, a term supported on a coordinate chain coset of `L`.
This module shows that each such term is a pure tensor over the diagonal blocks of `L`: the
modulus character `δ_P^{1/2}` is trivial on the support, the chain coset of `L` is the product
of chain cosets of the blocks, and the index `[L ∩ K : L ∩ w̃ I_C w̃⁻¹]` is the product of the
block indices. It also records the compression of each block chain coset to a rotation coset of
a parahoric subgroup of the block. This is the evaluation of the terms of formula (5) in the
proof of Waldspurger's lemma IV 3 (i). See the paired Markdown.
-/

noncomputable section

open MeasureTheory Set

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear Langlands.Geometric
  ParabolicConstantTerm ParahoricCosetConstantTerm BlockDiagonalCoset ParabolicCosetIndex
  RotationCosetConstantTerm DiagonalChainCoset ChainCosetCompression ValuativeRel
  Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace RotationCosetLeviBlocks

universe u

/-! ### The chain subgroup -/

section ChainSubgroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {n : ℕ}

theorem mem_chainCoset_iff {T : ℕ} {r : Fin n → ℤ} {k : ℤ} {x : GeneralLinear n F} :
    x ∈ chainCoset hϖ T r k ↔ MatBound hϖ T r k (x : Matrix (Fin n) (Fin n) F) ∧
      MatBound hϖ T r (-k) ((x⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
  Iff.rfl

/-- If `X` maps each `Λ_i` into `Λ_{i+d}` and `Y` maps each `Λ_i` into `Λ_{i+d'}`, then `X Y`
maps each `Λ_i` into `Λ_{i+d'+d}`. -/
theorem matBound_mul (T : ℕ) (r : Fin n → ℤ) {d d' : ℤ} {X Y : Matrix (Fin n) (Fin n) F}
    (hX : MatBound hϖ T r d X) (hY : MatBound hϖ T r d' Y) :
    MatBound hϖ T r (d' + d) (X * Y) := by
  classical
  rw [← mapsStep_iff] at hX hY ⊢
  intro i v hv
  rw [← Matrix.mulVec_mulVec, ← add_assoc]
  exact hX _ _ (hY i v hv)

/-- Products of chain cosets: `C(k) C(k') ⊆ C(k' + k)`. -/
theorem mul_mem_chainCoset {T : ℕ} {r : Fin n → ℤ} {k k' : ℤ} {x y : GeneralLinear n F}
    (hx : x ∈ chainCoset hϖ T r k) (hy : y ∈ chainCoset hϖ T r k') :
    x * y ∈ chainCoset hϖ T r (k' + k) := by
  rw [mem_chainCoset_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]
    exact matBound_mul hϖ T r hx.1 hy.1
  · rw [mul_inv_rev, Units.val_mul, show -(k' + k) = -k + -k' by ring]
    exact matBound_mul hϖ T r hy.2 hx.2

/-- The identity lies in the chain coset with shift `0`. -/
theorem one_mem_chainCoset (T : ℕ) (r : Fin n → ℤ) :
    (1 : GeneralLinear n F) ∈ chainCoset hϖ T r 0 := by
  have h : MatBound hϖ T r 0 ((1 : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
    intro p q hpq
    rw [Units.val_one] at hpq ⊢
    by_cases hpq' : p = q
    · subst hpq'
      rw [Matrix.one_apply_eq, ordOf_one hϖ]
      simp
    · exact (hpq (Matrix.one_apply_ne hpq')).elim
  refine (mem_chainCoset_iff hϖ).mpr ⟨h, ?_⟩
  rw [inv_one, neg_zero]
  exact h

/-- Inverses of chain cosets: `C(k)⁻¹ = C(-k)`. -/
theorem inv_mem_chainCoset {T : ℕ} {r : Fin n → ℤ} {k : ℤ} {x : GeneralLinear n F}
    (hx : x ∈ chainCoset hϖ T r k) : x⁻¹ ∈ chainCoset hϖ T r (-k) := by
  rw [mem_chainCoset_iff] at hx ⊢
  rw [inv_inv, neg_neg]
  exact ⟨hx.2, hx.1⟩

/-- The chain subgroup: the invertible matrices mapping each coordinate lattice `Λ_i` of the
jumps `r` (period `T`) onto itself, i.e. the chain coset with shift `0`. -/
def chainSubgroup (T : ℕ) (r : Fin n → ℤ) : Subgroup (GeneralLinear n F) where
  carrier := chainCoset hϖ T r 0
  mul_mem' := fun hx hy => by simpa using mul_mem_chainCoset hϖ hx hy
  one_mem' := one_mem_chainCoset hϖ T r
  inv_mem' := fun hx => by simpa using inv_mem_chainCoset hϖ hx

theorem mem_chainSubgroup {T : ℕ} {r : Fin n → ℤ} {x : GeneralLinear n F} :
    x ∈ chainSubgroup hϖ T r ↔ x ∈ chainCoset hϖ T r 0 :=
  Iff.rfl

end ChainSubgroup

/-! ### The modulus character on the support -/

section Modulus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

private theorem valuation_eq_zpow_ordOf {x : F} (hx : x ≠ 0) :
    valuation F x = valuation F (ϖ : F) ^ ordOf hϖ x := by
  obtain ⟨u, hu⟩ := exists_eq_zpow_ordOf_mul hϖ hx
  conv_lhs => rw [hu]
  have hu1 : valuation F ((u : 𝒪[F]) : F) = 1 :=
    (Valuation.integer.integers (valuation F)).valuation_unit u
  rw [map_mul, map_zpow₀, hu1, mul_one]

/-- If `e ord(x) = d a` and `e ord(y) = d b` with `e > 0`, then `|x|^b = |y|^a`. -/
private theorem abs_pow_eq {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) {e : ℕ} (he : 0 < e) {d : ℤ}
    {a b : ℕ} (hxa : (e : ℤ) * ordOf hϖ x = d * a) (hyb : (e : ℤ) * ordOf hϖ y = d * b) :
    (LocalFieldData.ofInstances F).normalizedAbs x ^ b =
      (LocalFieldData.ofInstances F).normalizedAbs y ^ a := by
  rw [TwistedLocalDescent.normalizedAbs_ofInstances, TwistedLocalDescent.normalizedAbs_ofInstances,
    ← map_pow, ← map_pow]
  apply Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq
  have hord : ordOf hϖ x * b = ordOf hϖ y * a := by
    have he' : (0 : ℤ) < e := by exact_mod_cast he
    have h1 : (e : ℤ) * (ordOf hϖ x * b) = (e : ℤ) * (ordOf hϖ y * a) := by
      rw [← mul_assoc, hxa, ← mul_assoc, hyb]
      ring
    exact mul_left_cancel₀ he'.ne' h1
  rw [map_pow, map_pow, valuation_eq_zpow_ordOf hϖ hx, valuation_eq_zpow_ordOf hϖ hy,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hord]

/-- **The modulus character is trivial on the support.** Let `C = α^e` with `e s = m + 1`. If a
block-diagonal `ℓ` lies in the coordinate chain coset of the jumps of `C` pulled back by `w`
with shift `d t(α)`, then `δ_P(ℓ)^{1/2} = 1`. -/
theorem leviHalfModulus_eq_one_of_mem {m s e : ℕ} (α : BlockShape s) (hN : e * s = m + 1)
    (B : BlockShape (m + 1)) (d : ℤ) (w : Equiv.Perm (Fin (m + 1))) (ℓ : B.Levi F)
    (hℓ : B.leviEmbedding F ℓ ∈ chainCoset hϖ (repeatShape α e (m + 1) hN).length
      (compositionJumps (repeatShape α e (m + 1) hN) ∘ w) (d * α.length)) :
    (LocalFieldData.ofInstances F).leviHalfModulus B ℓ = 1 := by
  have he : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at hN
  have hs : s ≤ m + 1 := hN ▸ Nat.le_mul_of_pos_left s he
  have hmem := (mem_permutation_rotationCoset_iff hϖ (repeatShape α e (m + 1) hN) hs
    (isShiftPeriodic_repeatShape α e hN) d w (B.leviEmbedding F ℓ)).mpr hℓ
  have hdet : ∀ i, (e : ℤ) * ordOf hϖ ((ℓ i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = d * B.size i := by
    intro i
    have h := ParabolicConjugateParahoric.ordOf_det_leviProjection_of_mem_rotationCoset hϖ B α hN
      d (B.leviInParabolic F ℓ) (permutation (m + 1) F w)⁻¹ (by
        rw [B.leviInParabolic_val, mul_comm (s : ℤ) d]
        simpa only [mul_assoc] using hmem) i
    rwa [B.leviProjection_section] at h
  have hne : ∀ i, ((ℓ i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ≠ 0 := fun i =>
    ((ℓ i).isUnit.map (Matrix.detMonoidHom)).ne_zero
  rw [(LocalFieldData.ofInstances F).leviHalfModulus_eq_one B ℓ,
    (LocalFieldData.ofInstances F).leviModulus_apply B ℓ]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  rw [div_eq_one]
  apply Units.ext
  apply NNReal.eq
  simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow, LocalFieldData.determinantNorm_coe]
  exact abs_pow_eq hϖ (hne i) (hne j) he (hdet i) (hdet j)

end Modulus

/-! ### Pure tensor factorization -/

section Factorization

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A block-diagonal matrix lies in `K = GL_n(𝒪_F)` exactly when its blocks do. -/
theorem leviEmbedding_mem_standardMaximalCompact_iff {n : ℕ} (B : BlockShape n) (ℓ : B.Levi F) :
    B.leviEmbedding F ℓ ∈ standardMaximalCompact F n ↔
      ∀ i, ℓ i ∈ standardMaximalCompact F (B.size i) :=
  TwistedVanDijk.leviEmbedding_mem_integralGL_iff B ℓ

/-- **The index as a product over the blocks.** For the permutation matrix `w̃` of `w⁻¹`,
`[K ∩ L : L ∩ w̃ I_C w̃⁻¹] = ∏_i [K_i : K_i ∩ H_i]`, where `H_i` is the chain subgroup of the
jumps of `C` pulled back by `w` and restricted to the `i`-th block of `B`. -/
theorem relIndex_conjugate_permutation_eq_prod (B C : BlockShape (m + 1))
    (w : Equiv.Perm (Fin (m + 1))) :
    (General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w)⁻¹).relIndex
        (standardMaximalCompact F (m + 1) ⊓ B.leviSubgroup F) =
      ∏ i, (chainSubgroup hϖ C.length (fun a => compositionJumps C (w (B.index i a)))).relIndex
        (standardMaximalCompact F (B.size i)) :=
  relIndex_leviSubgroup_eq_prod B _ _ (fun i => standardMaximalCompact F (B.size i))
    (fun i => chainSubgroup hϖ C.length (fun a => compositionJumps C (w (B.index i a))))
    (leviEmbedding_mem_standardMaximalCompact_iff B)
    (fun ℓ => by
      rw [mem_conjugate_permutation_iff hϖ C w, leviEmbedding_mem_chainCoset_iff]
      exact Iff.rfl)

/-- The index `[K ∩ L : L ∩ w̃ I_C w̃⁻¹]` is finite. -/
theorem relIndex_conjugate_permutation_ne_zero (B C : BlockShape (m + 1))
    (w : Equiv.Perm (Fin (m + 1))) :
    (General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w)⁻¹).relIndex
        (standardMaximalCompact F (m + 1) ⊓ B.leviSubgroup F) ≠ 0 := by
  set H := General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w)⁻¹ with hH
  have hopen : IsOpen (H : Set (GeneralLinear (m + 1) F)) := by
    have hset : (H : Set (GeneralLinear (m + 1) F)) =
        (fun x => ((permutation (m + 1) F w)⁻¹)⁻¹ * x * (permutation (m + 1) F w)⁻¹) ⁻¹'
          (J0 F (blkOf C) : Set (GeneralLinear (m + 1) F)) := by
      ext x
      exact General.mem_conjugate _ _ _
    rw [hset]
    obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    exact (SubfieldOrbitalDescent.isOpen_J0 hϖ' C).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have := finite_quotient F H hopen
  have h0 : H.relIndex (standardMaximalCompact F (m + 1)) ≠ 0 := by
    show (H.subgroupOf (standardMaximalCompact F (m + 1))).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  exact fun h => h0 (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)

variable [MeasurableSpace (standardMaximalCompact F (m + 1))]
  [BorelSpace (standardMaximalCompact F (m + 1))]

open Classical in
/-- **The constant term of a rotation coset as a sum of pure tensors.** Let `C = α^e` with
`e s = m + 1`, `φ = [K : I_C] 1_{ζ^{d s} I_C}` and `D` a linear form on the Levi of `P(B)`
invariant under conjugation by `L ∩ K`. For each minimal representative `w` of
`MinimalRepresentatives B C` and each block `i` of `B`, let `g_{w,i}` be the function on
`GL_{B_i}(F)` equal to `[K_i : K_i ∩ H_{w,i}]` on the coordinate chain coset of the jumps
`a ↦ cj_C(w(B.index i a))` with shift `d t(α)` and `0` elsewhere, where `H_{w,i}` is the chain
subgroup of the same jumps. Then `D(φ^P) = ∑_w D(⊗_i g_{w,i})`. -/
theorem distribution_constantTerm_eq_sum_piTensor {s e : ℕ} (α : BlockShape s)
    (hN : e * s = m + 1) (B : BlockShape (m + 1)) (d : ℤ)
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) then
      (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
        (standardMaximalCompact F (m + 1))).index : ℂ) else 0)
    (g : MinimalRepresentatives B (repeatShape α e (m + 1) hN) →
      ∀ i : Fin B.length, SchwartzBruhat (GeneralLinear (B.size i) F))
    (hg : ∀ w i y, g w i y = if y ∈ chainCoset hϖ (repeatShape α e (m + 1) hN).length
        (fun a => compositionJumps (repeatShape α e (m + 1) hN) (w.val (B.index i a)))
        (d * α.length) then
      ((chainSubgroup hϖ (repeatShape α e (m + 1) hN).length
        (fun a => compositionJumps (repeatShape α e (m + 1) hN) (w.val (B.index i a)))).relIndex
          (standardMaximalCompact F (B.size i)) : ℂ) else 0)
    (D : Distribution (B.Levi F))
    (hD : ∀ l : B.Levi F, B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) :
    D (normalizedParabolicConstantTerm F B φ) = ∑ w, D (SchwartzBruhat.piTensor (g w)) := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at hN
  have hs : s ≤ m + 1 := hN ▸ Nat.le_mul_of_pos_left s he
  obtain ⟨c, hc⟩ : ∃ c : MinimalRepresentatives B (repeatShape α e (m + 1) hN) → ℂ, ∀ w, c w =
      ((General.conjugate (J0 F (blkOf (repeatShape α e (m + 1) hN)))
        (permutation (m + 1) F w.val)⁻¹).relIndex
          (standardMaximalCompact F (m + 1) ⊓ B.leviSubgroup F) : ℂ) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ w, c w ≠ 0 := fun w => by
    rw [hc w]
    exact Nat.cast_ne_zero.mpr (relIndex_conjugate_permutation_ne_zero B _ w.val)
  let ψ : MinimalRepresentatives B (repeatShape α e (m + 1) hN) → SchwartzBruhat (B.Levi F) :=
    fun w => (c w)⁻¹ • SchwartzBruhat.piTensor (g w)
  have hψ : ∀ w ℓ, ψ w ℓ = if B.leviEmbedding F ℓ ∈
      chainCoset hϖ (repeatShape α e (m + 1) hN).length
        (compositionJumps (repeatShape α e (m + 1) hN) ∘ w.val) (d * α.length) then
      ((LocalFieldData.ofInstances F).leviHalfModulus B ℓ : ℂ) else 0 := by
    intro w ℓ
    have hψw : ψ w ℓ = (c w)⁻¹ * ∏ i, g w i (ℓ i) := rfl
    rw [hψw]
    by_cases hmem : B.leviEmbedding F ℓ ∈ chainCoset hϖ (repeatShape α e (m + 1) hN).length
        (compositionJumps (repeatShape α e (m + 1) hN) ∘ w.val) (d * α.length)
    · rw [ite_eq_left hmem, leviHalfModulus_eq_one_of_mem hϖ α hN B d w.val ℓ hmem, Units.val_one]
      have hi := (leviEmbedding_mem_chainCoset_iff hϖ _ _ _ B ℓ).mp hmem
      have hprod : ∏ i, g w i (ℓ i) = c w := by
        rw [hc w, relIndex_conjugate_permutation_eq_prod hϖ B _ w.val, Nat.cast_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [hg]; exact ite_eq_left (hi i)
      rw [hprod, inv_mul_cancel₀ (hc0 w)]
    · rw [ite_eq_right hmem]
      obtain ⟨i, hi⟩ : ∃ i, ℓ i ∉ chainCoset hϖ (repeatShape α e (m + 1) hN).length
          (fun a => compositionJumps (repeatShape α e (m + 1) hN) (w.val (B.index i a)))
          (d * α.length) := by
        by_contra hcon
        push Not at hcon
        exact hmem ((leviEmbedding_mem_chainCoset_iff hϖ _ _ _ B ℓ).mpr hcon)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hg]; exact ite_eq_right hi), mul_zero]
  have key := distribution_constantTerm_rotationCoset hϖ B (repeatShape α e (m + 1) hN) hs
    (isShiftPeriodic_repeatShape α e hN) d φ hφ ψ hψ D hD
  rw [key]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← hc w, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hc0 w)]

end Factorization

/-! ### The block chain cosets -/

section Blocks

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

private theorem gcd_mul_eq {d : ℤ} {e τ : ℕ} (hde : IsCoprime d (e : ℤ)) :
    Int.gcd (d * τ) ((e * τ : ℕ) : ℤ) = τ := by
  rw [Nat.cast_mul, Int.gcd_mul_right, Int.isCoprime_iff_gcd_eq_one.mp hde, one_mul]
  simp

/-- **Periodicity of the counts (condition (4)).** Let `T = e τ` and `d` be coprime to `e`. If the
chain coset of `(T, r, d τ)` is nonempty, the number of coordinates `p` with `r_p ≡ i (mod T)` is
`τ`-periodic in `i`. -/
theorem jumpCount_periodic_of_mem {n : ℕ} {r : Fin n → ℤ} {T τ e : ℕ} (hTe : T = e * τ)
    (hT : 0 < T) {d : ℤ} (hde : IsCoprime d (e : ℤ)) {x : GeneralLinear n F}
    (hx : x ∈ chainCoset hϖ T r (d * τ)) (y : ℤ) :
    jumpCount T r (y + τ) = jumpCount T r y := by
  subst hTe
  have h := jumpCount_periodic_gcd r (fun z => jumpCount_add_eq hϖ (e * τ) r hT hx z) y
  rwa [gcd_mul_eq hde] at h

/-- If the counts are not `τ`-periodic, the chain coset of `(e τ, r, d τ)` is empty. -/
theorem chainCoset_eq_empty_of_not_periodic {n : ℕ} {r : Fin n → ℤ} {T τ e : ℕ}
    (hTe : T = e * τ) (hT : 0 < T) {d : ℤ} (hde : IsCoprime d (e : ℤ))
    (hnot : ¬ ∀ y, jumpCount T r (y + τ) = jumpCount T r y) :
    chainCoset hϖ T r (d * τ) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hx => hnot (jumpCount_periodic_of_mem hϖ hTe hT hde hx)

/-- **The chain subgroup of compressed jumps.** Under the hypotheses of
`ChainCosetCompression.compression`, the chain subgroup of `(T, r)` is the standard parahoric
subgroup of the level shape of `r`. -/
theorem chainSubgroup_eq_J0 {m : ℕ} {r : Fin (m + 1) → ℤ} (hr : Antitone r) {T τ e : ℕ}
    (hTe : T = e * τ) (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T)
    (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) :
    chainSubgroup hϖ T r = J0 F (blkOf (levelShape r)) := by
  obtain ⟨s, -, hmem⟩ := mem_chainCoset_iff_rotation hϖ hr hTe h0 hT hper
  ext x
  have h := hmem 0 x
  simp only [zero_mul, zpow_zero, inv_one, one_mul] at h
  exact h

end Blocks

end RotationCosetLeviBlocks

universe u

open RotationCosetLeviBlocks

open Classical in
/-- **Block factorization of the constant term of a rotation coset.** Let `F` be a
nonarchimedean local field with uniformizer `ϖ`, `K_n = GL_n(𝒪_F)`, `ζ = iwahoriRotation hϖ m`,
and for a block shape `α` of `s` and `e s = m + 1` let `C = α^e = repeatShape α e (m + 1) hN`.
For jumps `r` with period `T`, `chainCoset hϖ T r k` is the coordinate chain coset and
`chainSubgroup hϖ T r` the chain subgroup (the chain coset with shift `0`).

* If a block-diagonal `ℓ` lies in the chain coset of the jumps of `C` pulled back by `w`, with
  shift `d t(α)`, then `δ_P(ℓ)^{1/2} = 1`.
* For the permutation matrix `w̃` of `w⁻¹`, `[K ∩ L : L ∩ w̃ I_C w̃⁻¹]` is the product over the
  blocks `i` of `B` of `[K_{B_i} : K_{B_i} ∩ H_i]`, `H_i` the chain subgroup of the jumps of `C`
  pulled back by `w` and restricted to the `i`-th block.
* For `φ = [K : I_C] 1_{ζ^{d s} I_C}` and a linear form `D` on the Levi invariant under
  conjugation by `L ∩ K`, `D(φ^P) = ∑_w D(⊗_i g_{w,i})`, the sum over the minimal representatives
  of `MinimalRepresentatives B C`, where `g_{w,i}` is `[K_{B_i} : K_{B_i} ∩ H_{w,i}]` times the
  indicator of the chain coset of the restricted jumps with shift `d t(α)`.
* If `T = e τ`, `d` is coprime to `e` and the chain coset of `(T, r, d τ)` is nonempty, the counts
  `jumpCount T r` are `τ`-periodic.
* If moreover `r : Fin (m + 1) → ℤ` is antitone with values in `[0, T)`, the chain subgroup of
  `(T, r)` is the parahoric subgroup `J0 F (blkOf (levelShape r))`, and for some `s` with
  `e s = m + 1` the chain coset of `(T, r, ν τ)` is `ζ^{ν s} J0 F (blkOf (levelShape r))`. -/
def RotationCosetLeviBlocksStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ),
    (∀ {m s e : ℕ} (α : BlockShape s) (hN : e * s = m + 1) (B : BlockShape (m + 1)) (d : ℤ)
      (w : Equiv.Perm (Fin (m + 1))) (ℓ : B.Levi F),
      B.leviEmbedding F ℓ ∈ chainCoset hϖ (repeatShape α e (m + 1) hN).length
        (compositionJumps (repeatShape α e (m + 1) hN) ∘ w) (d * α.length) →
      (LocalFieldData.ofInstances F).leviHalfModulus B ℓ = 1) ∧
    (∀ {m : ℕ} (B C : BlockShape (m + 1)) (w : Equiv.Perm (Fin (m + 1))),
      (General.conjugate (J0 F (blkOf C)) (permutation (m + 1) F w)⁻¹).relIndex
          (standardMaximalCompact F (m + 1) ⊓ B.leviSubgroup F) =
        ∏ i, (chainSubgroup hϖ C.length (fun a => compositionJumps C (w (B.index i a)))).relIndex
          (standardMaximalCompact F (B.size i))) ∧
    (∀ {m s e : ℕ} (α : BlockShape s) (hN : e * s = m + 1) (B : BlockShape (m + 1)) (d : ℤ)
      [MeasurableSpace (standardMaximalCompact F (m + 1))]
      [BorelSpace (standardMaximalCompact F (m + 1))]
      [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
      (φ : SchwartzBruhat (GeneralLinear (m + 1) F)),
      (∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
          J0 F (blkOf (repeatShape α e (m + 1) hN)) then
        (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
          (standardMaximalCompact F (m + 1))).index : ℂ) else 0) →
      ∀ (g : MinimalRepresentatives B (repeatShape α e (m + 1) hN) →
        ∀ i : Fin B.length, SchwartzBruhat (GeneralLinear (B.size i) F)),
      (∀ w i y, g w i y = if y ∈ chainCoset hϖ (repeatShape α e (m + 1) hN).length
          (fun a => compositionJumps (repeatShape α e (m + 1) hN) (w.val (B.index i a)))
          (d * α.length) then
        ((chainSubgroup hϖ (repeatShape α e (m + 1) hN).length
          (fun a => compositionJumps (repeatShape α e (m + 1) hN) (w.val (B.index i a)))).relIndex
            (standardMaximalCompact F (B.size i)) : ℂ) else 0) →
      ∀ D : Distribution (B.Levi F),
      (∀ l : B.Levi F, B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
        ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
      D (normalizedParabolicConstantTerm F B φ) = ∑ w, D (SchwartzBruhat.piTensor (g w))) ∧
    (∀ {n : ℕ} {r : Fin n → ℤ} {T τ e : ℕ}, T = e * τ → 0 < T → ∀ {d : ℤ},
      IsCoprime d (e : ℤ) → ∀ {x : GeneralLinear n F}, x ∈ chainCoset hϖ T r (d * τ) →
        ∀ y, jumpCount T r (y + τ) = jumpCount T r y) ∧
    ∀ {m : ℕ} {r : Fin (m + 1) → ℤ}, Antitone r → ∀ {T τ e : ℕ}, T = e * τ →
      (∀ a, 0 ≤ r a) → (∀ a, r a < T) → (∀ y, jumpCount T r (y + τ) = jumpCount T r y) →
        chainSubgroup hϖ T r = J0 F (blkOf (levelShape r)) ∧
        ∃ s : ℕ, e * s = m + 1 ∧ ∀ (ν : ℤ) (x : GeneralLinear (m + 1) F),
          x ∈ chainCoset hϖ T r (ν * τ) ↔
            (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf (levelShape r))

theorem rotationCosetLeviBlocks : RotationCosetLeviBlocksStatement.{u} :=
  fun _ _ _ _ _ _ hϖ =>
    ⟨fun α hN B d w ℓ h => leviHalfModulus_eq_one_of_mem hϖ α hN B d w ℓ h,
      fun B C w => relIndex_conjugate_permutation_eq_prod hϖ B C w,
      fun α hN B d _ _ _ _ φ hφ g hg D hD =>
        distribution_constantTerm_eq_sum_piTensor hϖ α hN B d φ hφ g hg D hD,
      fun hTe hT _ hde _ hx y => jumpCount_periodic_of_mem hϖ hTe hT hde hx y,
      fun hr _ _ _ hTe h0 hT hper => ⟨chainSubgroup_eq_J0 hϖ hr hTe h0 hT hper,
        mem_chainCoset_iff_rotation hϖ hr hTe h0 hT hper⟩⟩

end Langlands.BaseChange
