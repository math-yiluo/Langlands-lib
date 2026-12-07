import Langlands.BaseChange.RotationCosetLeviBlocks
import Langlands.BaseChange.MinimalRepresentativeTables
import Langlands.BaseChange.SubfieldOrbitalDescent

/-!
# The constant term of a rotation coset as a sum over tables

Waldspurger's lemma IV 3: let `e > 0`, `d` coprime to `e`, `α` a block shape of `s`, `C = α^e`
and `φ = [K : I_C] 1_{ζ^{d s} I_C}` on `GL_{e s}(F)`. For a block shape `λ` and a linear form `D`
on the Levi subgroup of `P(λ)` invariant under conjugation by `L ∩ K`:

* (i) if `λ = e μ`, then `D(φ^P) = ∑_{a ∈ M(α, μ)} D(⊗_j f_{a,j})`, where `f_{a,j}` is the
  rotation test `[K_j : I_{(a_j)^e}] 1_{ζ_j^{d μ_j} I_{(a_j)^e}}` on `GL_{λ_j}(F)`;
* (ii) if some part of `λ` is not divisible by `e`, then `D(φ^P) = 0`.

See the paired Markdown.
-/

noncomputable section

open MeasureTheory Set

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear Langlands.Geometric
  DiagonalChainCoset ChainCosetCompression RotationCosetLeviBlocks MinimalRepresentativeTables
  RepeatedBlockShape Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
  ValuativeRel

namespace RotationCosetTables

universe u

/-! ### Rotation tests on `GL_N` -/

section Tests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- The Iwahori rotation `ζ` of `GL_N(F)` (and `1` for `N = 0`). -/
def blockRotation : (N : ℕ) → GeneralLinear N F
  | 0 => 1
  | m + 1 => iwahoriRotation hϖ m

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem blockRotation_succ (m : ℕ) : blockRotation hϖ (m + 1) = iwahoriRotation hϖ m :=
  rfl

instance subsingleton_generalLinear_zero : Subsingleton (GeneralLinear 0 F) :=
  ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem J0_eq_univ_zero (X : BlockShape 0) :
    (J0 F (blkOf X) : Set (GeneralLinear 0 F)) = Set.univ :=
  Set.eq_univ_of_forall fun x => Subsingleton.elim (1 : GeneralLinear 0 F) x ▸ (J0 F _).one_mem

include hϖ in
theorem isOpen_J0_blk {N : ℕ} (X : BlockShape N) :
    IsOpen (J0 F (blkOf X) : Set (GeneralLinear N F)) := by
  cases N with
  | zero => rw [J0_eq_univ_zero]; exact isOpen_univ
  | succ m => exact SubfieldOrbitalDescent.isOpen_J0 hϖ X

include hϖ in
theorem isCompact_J0_blk {N : ℕ} (X : BlockShape N) :
    IsCompact (J0 F (blkOf X) : Set (GeneralLinear N F)) := by
  cases N with
  | zero => exact Set.subsingleton_of_subsingleton.isCompact
  | succ m => exact SubfieldOrbitalDescent.isCompact_J0 hϖ X

/-- The rotation coset `ζ^k I_X` of `GL_N(F)`. -/
def rotationCoset {N : ℕ} (X : BlockShape N) (k : ℤ) : Set (GeneralLinear N F) :=
  {x | (blockRotation hϖ N ^ k)⁻¹ * x ∈ J0 F (blkOf X)}

theorem isOpen_rotationCoset {N : ℕ} (X : BlockShape N) (k : ℤ) :
    IsOpen (rotationCoset hϖ X k) :=
  (isOpen_J0_blk hϖ X).preimage (continuous_const.mul continuous_id)

theorem isCompact_rotationCoset {N : ℕ} (X : BlockShape N) (k : ℤ) :
    IsCompact (rotationCoset hϖ X k) :=
  (Homeomorph.mulLeft (blockRotation hϖ N ^ k)⁻¹).isCompact_preimage.mpr (isCompact_J0_blk hϖ X)

theorem isClosed_rotationCoset {N : ℕ} (X : BlockShape N) (k : ℤ) :
    IsClosed (rotationCoset hϖ X k) :=
  (Subgroup.isClosed_of_isOpen _ (isOpen_J0_blk hϖ X)).preimage (continuous_const.mul continuous_id)

/-- The rotation test `[K_N : I_X] 1_{ζ^k I_X}` on `GL_N(F)`. -/
def rotationCosetTest {N : ℕ} (X : BlockShape N) (k : ℤ) : SchwartzBruhat (GeneralLinear N F) :=
  ⟨(rotationCoset hϖ X k).indicator
      fun _ => (((J0 F (blkOf X)).relIndex (standardMaximalCompact F N) : ℕ) : ℂ),
    ((LocallyConstant.const (GeneralLinear N F)
      (((J0 F (blkOf X)).relIndex (standardMaximalCompact F N) : ℕ) : ℂ)).indicator
      ⟨isClosed_rotationCoset hϖ X k, isOpen_rotationCoset hϖ X k⟩).isLocallyConstant,
    HasCompactSupport.intro (isCompact_rotationCoset hϖ X k)
      (fun _ hx => Set.indicator_of_notMem hx _)⟩

open Classical in
theorem rotationCosetTest_apply {N : ℕ} (X : BlockShape N) (k : ℤ) (x : GeneralLinear N F) :
    rotationCosetTest hϖ X k x =
      if (blockRotation hϖ N ^ k)⁻¹ * x ∈ J0 F (blkOf X) then
        (((J0 F (blkOf X)).relIndex (standardMaximalCompact F N) : ℕ) : ℂ) else 0 := by
  change (rotationCoset hϖ X k).indicator
    (fun _ => (((J0 F (blkOf X)).relIndex (standardMaximalCompact F N) : ℕ) : ℂ)) x = _
  rw [Set.indicator_apply]
  rfl

/-- **Block chain cosets on `GL_N`.** For antitone jumps `r : Fin N → ℤ` with values in `[0, T)`,
`T = e τ` and `τ`-periodic jump counts, the chain subgroup is the parahoric subgroup of the level
shape of `r`, and for some `s` with `e s = N` the chain coset of `(T, r, ν τ)` is the rotation
coset `ζ^{ν s} J0 F (blkOf (levelShape r))`. -/
theorem chainCoset_eq_rotationCoset {N : ℕ} {r : Fin N → ℤ} (hr : Antitone r) {T τ e : ℕ}
    (hTe : T = e * τ) (h0 : ∀ a, 0 ≤ r a) (hT : ∀ a, r a < T)
    (hper : ∀ y, jumpCount T r (y + τ) = jumpCount T r y) (hN : 0 < N) :
    chainSubgroup hϖ T r = J0 F (blkOf (levelShape r)) ∧ ∃ s : ℕ, e * s = N ∧
      ∀ (ν : ℤ) (x : GeneralLinear N F), x ∈ chainCoset hϖ T r (ν * τ) ↔
        (blockRotation hϖ N ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf (levelShape r)) := by
  obtain ⟨m', rfl⟩ : ∃ m', N = m' + 1 := ⟨N - 1, by omega⟩
  exact ⟨chainSubgroup_eq_J0 hϖ hr hTe h0 hT hper,
    mem_chainCoset_iff_rotation hϖ hr hTe h0 hT hper⟩

end Tests

/-! ### Scaled shapes and periodic tables -/

section Combinatorics

/-- The block shape `e μ`: the parts of `μ` multiplied by `e`. -/
def scaleShape {k : ℕ} (μ : BlockShape k) (e N : ℕ) (hN : e * k = N) (he : 0 < e) :
    BlockShape N where
  length := μ.length
  size j := e * μ.size j
  positive j := Nat.mul_pos he (μ.positive j)
  sum_eq := by rw [← Finset.mul_sum, μ.sum_eq, hN]

/-- Summing a function of `i mod τ` over `i < e τ` gives `e` times its sum over `Fin τ`. -/
theorem sum_mod_eq {e τ : ℕ} (f : Fin τ → ℕ) :
    ∑ i : Fin (e * τ), f ⟨i % τ, Nat.mod_lt _ (length_pos_of_lt i.isLt)⟩ = e * ∑ r, f r := by
  rw [← Fintype.sum_equiv finProdFinEquiv (fun x => f x.2) _ ?_]
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro x
    congr 1
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]

/-- The jump counts of `stepJumps v` are `τ`-periodic exactly when `v` is `τ`-periodic. -/
theorem jumpCount_periodic_iff {T N τ e : ℕ} (v : Fin T → ℕ) (hv : ∑ i, v i = N)
    (hTe : T = e * τ) (hT : 0 < T) :
    (∀ y, jumpCount T (stepJumps v hv) (y + τ) = jumpCount T (stepJumps v hv) y) ↔
      ∀ k : Fin T, v k = v ⟨k % τ, (Nat.mod_le _ _).trans_lt k.isLt⟩ := by
  have hτT : (τ : ℤ) ∣ T := ⟨e, by rw [hTe]; push_cast; ring⟩
  constructor
  · intro hper k
    have hq : ∀ (q : ℕ) (y : ℤ), jumpCount T (stepJumps v hv) (y + (q : ℤ) * τ) =
        jumpCount T (stepJumps v hv) y := by
      intro q
      induction q with
      | zero => intro y; simp
      | succ q ih =>
        intro y
        rw [show y + ((q + 1 : ℕ) : ℤ) * τ = (y + (q : ℤ) * τ) + τ by push_cast; ring, hper, ih]
    obtain ⟨k', hk'⟩ : ∃ k' : Fin T, k' = ⟨k % τ, (Nat.mod_le _ _).trans_lt k.isLt⟩ := ⟨_, rfl⟩
    rw [← hk']
    have hk'v : (k' : ℕ) = k % τ := by rw [hk']
    have hk : ((k : ℕ) : ℤ) = τ * ((k / τ : ℕ) : ℤ) + ((k' : ℕ) : ℤ) := by
      rw [hk'v]; exact_mod_cast (Nat.div_add_mod k τ).symm
    have h1 := jumpCount_stepJumps_of_dvd v hv ((T : ℤ) - 1 - k) k (by simp)
    have h2 := jumpCount_stepJumps_of_dvd v hv ((T : ℤ) - 1 - k + ((k / τ : ℕ) : ℤ) * τ) k' (by
      have : ((T : ℤ) - 1 - ((T : ℤ) - 1 - k + ((k / τ : ℕ) : ℤ) * τ)) - ((k' : ℕ) : ℤ) = 0 := by
        linear_combination hk
      rw [this]
      exact dvd_zero _)
    rw [← h1, ← h2, hq]
  · intro hcol y
    have hT' : (0 : ℤ) < T := by exact_mod_cast hT
    rw [jumpCount_stepJumps v hv hT, jumpCount_stepJumps v hv hT]
    refine (hcol _).trans (Eq.trans ?_ (hcol _).symm)
    congr 1
    apply Fin.ext
    simp only
    have h1 := Int.emod_nonneg ((T : ℤ) - 1 - (y + τ)) hT'.ne'
    have h2 := Int.emod_nonneg ((T : ℤ) - 1 - y) hT'.ne'
    have key : ((T : ℤ) - 1 - (y + τ)) % T % τ = ((T : ℤ) - 1 - y) % T % τ := by
      rw [Int.emod_emod_of_dvd _ hτT, Int.emod_emod_of_dvd _ hτT]
      exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
    rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2] at key
    exact_mod_cast key

theorem genShape_congr {T N : ℕ} {v v' : Fin T → ℕ} (h : v = v') (hv : ∑ i, v i = N)
    (hv' : ∑ i, v' i = N) : genShape v hv = genShape v' hv' := by
  subst h
  rfl

variable {s k : ℕ} (α : BlockShape s) (μ : BlockShape k)

/-- The `j`-th column of a table `a ∈ M(α, μ)` repeated `e` times: the composition `(a_j)^e`. -/
def periodicColumn (a : Tables α μ) (e : ℕ) (j : Fin μ.length) : Fin (e * α.length) → ℕ :=
  fun i => a.1 ⟨i % α.length, Nat.mod_lt _ (length_pos_of_lt i.isLt)⟩ j

theorem sum_periodicColumn (a : Tables α μ) (e : ℕ) (j : Fin μ.length) :
    ∑ i, periodicColumn α μ a e j i = e * μ.size j :=
  (sum_mod_eq (fun r => a.1 r j)).trans (by rw [a.2.2 j])

/-- The block shape of the composition `(a_j)^e` with its zero parts removed. -/
def periodicShape (a : Tables α μ) (e : ℕ) (j : Fin μ.length) : BlockShape (e * μ.size j) :=
  genShape (periodicColumn α μ a e j) (sum_periodicColumn α μ a e j)

variable {m e : ℕ} (hN : e * s = m + 1) (hk : e * k = m + 1) (he : 0 < e)

/-- The periodic table in `M(α^e, e μ)` with first rows `a`. -/
def extendTable (a : Tables α μ) :
    Tables (repeatShape α e (m + 1) hN) (scaleShape μ e (m + 1) hk he) :=
  ⟨fun i j => periodicColumn α μ a e j i, fun _ => a.2.1 _, fun j => sum_periodicColumn α μ a e j⟩

/-- The first `t(α)` rows of a periodic table in `M(α^e, e μ)`. -/
def restrictTable (b : Tables (repeatShape α e (m + 1) hN) (scaleShape μ e (m + 1) hk he))
    (hb : ∀ i j, b.1 i j = b.1 ⟨i % α.length, (Nat.mod_le _ _).trans_lt i.isLt⟩ j) :
    Tables α μ :=
  ⟨fun r j => b.1 ⟨r, r.isLt.trans_le (Nat.le_mul_of_pos_left _ he)⟩ j,
    fun r => (b.2.1 _).trans (congrArg α.size (Fin.ext (Nat.mod_eq_of_lt r.isLt))),
    fun j => Nat.eq_of_mul_eq_mul_left he <| by
      rw [← sum_mod_eq (e := e)
        (fun r : Fin α.length => b.1 ⟨r, r.isLt.trans_le (Nat.le_mul_of_pos_left _ he)⟩ j)]
      exact (Finset.sum_congr rfl fun i _ => (hb i j).symm).trans (b.2.2 j)⟩

theorem restrictTable_extendTable (a : Tables α μ) (hb) :
    restrictTable α μ hN hk he (extendTable α μ hN hk he a) hb = a := by
  apply Subtype.ext
  funext r j
  change a.1 ⟨r % α.length, _⟩ j = a.1 r j
  exact congrArg (fun x => a.1 x j) (Fin.ext (Nat.mod_eq_of_lt r.isLt))

theorem extendTable_restrictTable (b : Tables (repeatShape α e (m + 1) hN)
    (scaleShape μ e (m + 1) hk he)) (hb) :
    extendTable α μ hN hk he (restrictTable α μ hN hk he b hb) = b := by
  apply Subtype.ext
  funext i j
  exact (hb i j).symm

theorem extendTable_periodic (a : Tables α μ) (i : Fin (e * α.length)) (j : Fin μ.length) :
    (extendTable α μ hN hk he a).1 i j =
      (extendTable α μ hN hk he a).1 ⟨i % α.length, (Nat.mod_le _ _).trans_lt i.isLt⟩ j := by
  change a.1 _ j = a.1 _ j
  exact congrArg (fun x => a.1 x j) (Fin.ext (Nat.mod_mod (i : ℕ) α.length).symm)

theorem extendTable_injective : Function.Injective (extendTable α μ hN hk he) := by
  intro a a' h
  refine (restrictTable_extendTable α μ hN hk he a (extendTable_periodic α μ hN hk he a)).symm.trans
    (Eq.trans ?_ (restrictTable_extendTable α μ hN hk he a' (extendTable_periodic α μ hN hk he a')))
  apply Subtype.ext
  exact congrArg (fun b : Tables (repeatShape α e (m + 1) hN) (scaleShape μ e (m + 1) hk he) =>
    fun (r : Fin α.length) (j : Fin μ.length) =>
      b.1 ⟨r, r.isLt.trans_le (Nat.le_mul_of_pos_left _ he)⟩ j) h

end Combinatorics

/-! ### Periodic blocks of minimal representatives -/

section Periodic

variable {m : ℕ}

/-- The jumps of the composition chain of `C`, pulled back by `w` to the `i`-th block of `B`. -/
abbrev restrictedJumps (B C : BlockShape (m + 1)) (w : Equiv.Perm (Fin (m + 1)))
    (i : Fin B.length) : Fin (B.size i) → ℤ :=
  fun a => compositionJumps C (w (B.index i a))

/-- The counts modulo `C.length` of the restricted jumps of the `i`-th block are `τ`-periodic. -/
abbrev IsPeriodicBlock (B C : BlockShape (m + 1)) (τ : ℕ) (w : Equiv.Perm (Fin (m + 1)))
    (i : Fin B.length) : Prop :=
  ∀ y : ℤ, jumpCount C.length (restrictedJumps B C w i) (y + τ) =
    jumpCount C.length (restrictedJumps B C w i) y

theorem length_pos (C : BlockShape (m + 1)) : 0 < C.length :=
  (blockIndex C 0).pos

/-- For a minimal representative `w` of `B` and `C = α^e`, the `i`-th block is periodic exactly
when the `i`-th column of the table of `w` is `t(α)`-periodic. -/
theorem isPeriodicBlock_iff {s e : ℕ} (α : BlockShape s) (hN : e * s = m + 1)
    (B : BlockShape (m + 1)) (w : MinimalRepresentatives B (repeatShape α e (m + 1) hN))
    (i : Fin B.length) :
    IsPeriodicBlock B (repeatShape α e (m + 1) hN) α.length w.val i ↔
      ∀ r : Fin (e * α.length), (tablesEquiv B _ w).1 r i =
        (tablesEquiv B _ w).1 ⟨r % α.length, (Nat.mod_le _ _).trans_lt r.isLt⟩ i := by
  have h := restrictedJumps_eq_stepJumps w.2 i
  have key := jumpCount_periodic_iff (T := (repeatShape α e (m + 1) hN).length) (e := e)
    (τ := α.length) (fun r => blockTable B (repeatShape α e (m + 1) hN) w.1 r i)
    (sum_blockTable_col B (repeatShape α e (m + 1) hN) w.1 i) rfl (length_pos _)
  rw [← h] at key
  exact key

end Periodic

/-! ### The constant term -/

section Main

theorem piTensor_eq_zero {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (f : ∀ i, SchwartzBruhat (X i)) (j : ι) (hj : f j = 0) : SchwartzBruhat.piTensor f = 0 :=
  Subtype.ext <| funext fun x => Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; rfl)

noncomputable instance fintypeTables {p q : ℕ} (X : BlockShape p) (Y : BlockShape q) :
    Fintype (Tables X Y) :=
  Fintype.ofFinite _

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}
  [MeasurableSpace (standardMaximalCompact F (m + 1))]
  [BorelSpace (standardMaximalCompact F (m + 1))]

open Classical in
/-- **The constant term as a sum over periodic blocks.** Let `C = α^e` with `e s = m + 1`, `d`
coprime to `e`, `φ = [K : I_C] 1_{ζ^{d s} I_C}` and `D` a linear form on the Levi subgroup of
`P(B)` invariant under conjugation by `L ∩ K`. Then `D(φ^P)` is the sum over the minimal
representatives `w` of `D(⊗_i f_{w,i})`, where `f_{w,i}` is the rotation test of the level shape
of the restricted jumps with exponent `d B_i / e` if the `i`-th block is periodic and `0`
otherwise. -/
theorem distribution_constantTerm_eq_sum_periodic {s e : ℕ} (α : BlockShape s)
    (hN : e * s = m + 1) (B : BlockShape (m + 1)) {d : ℤ} (hde : IsCoprime d (e : ℤ))
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) then
      (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
        (standardMaximalCompact F (m + 1))).index : ℂ) else 0)
    (D : Distribution (B.Levi F))
    (hD : ∀ l : B.Levi F, B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) :
    D (normalizedParabolicConstantTerm F B φ) =
      ∑ w : MinimalRepresentatives B (repeatShape α e (m + 1) hN),
        D (SchwartzBruhat.piTensor fun i =>
          if IsPeriodicBlock B (repeatShape α e (m + 1) hN) α.length w.val i then
            rotationCosetTest hϖ
              (levelShape (restrictedJumps B (repeatShape α e (m + 1) hN) w.val i))
              (d * ((B.size i / e : ℕ) : ℤ))
          else 0) := by
  have he : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at hN
  refine distribution_constantTerm_eq_sum_piTensor hϖ α hN B d φ hφ
    (fun w i => if IsPeriodicBlock B (repeatShape α e (m + 1) hN) α.length w.val i then
      rotationCosetTest hϖ (levelShape (restrictedJumps B (repeatShape α e (m + 1) hN) w.val i))
        (d * ((B.size i / e : ℕ) : ℤ))
      else 0) (fun w i y => ?_) D hD
  obtain ⟨hanti, hbd⟩ := antitone_restrictedJumps w.2 i
  by_cases hp : IsPeriodicBlock B (repeatShape α e (m + 1) hN) α.length w.val i
  · obtain ⟨hsub, s', hs', hmem⟩ := chainCoset_eq_rotationCoset hϖ hanti
      (T := (repeatShape α e (m + 1) hN).length) (e := e) (τ := α.length)
      rfl (fun a => (hbd a).1) (fun a => (hbd a).2) hp (B.positive i)
    have hdiv : B.size i / e = s' := by rw [← hs']; exact Nat.mul_div_cancel_left s' he
    rw [ite_eq_left hp, rotationCosetTest_apply, hdiv, hsub]
    exact if_congr (hmem d y).symm rfl rfl
  · rw [ite_eq_right hp, chainCoset_eq_empty_of_not_periodic hϖ
      (T := (repeatShape α e (m + 1) hN).length) (e := e) rfl (length_pos _) hde hp]
    exact (ite_eq_right (Set.notMem_empty y)).symm

open Classical in
/-- **Lemma IV 3 (ii).** If some part of `B` is not divisible by `e`, then `D(φ^P) = 0`. -/
theorem distribution_constantTerm_eq_zero {s e : ℕ} (α : BlockShape s)
    (hN : e * s = m + 1) (B : BlockShape (m + 1)) {d : ℤ} (hde : IsCoprime d (e : ℤ))
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) then
      (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
        (standardMaximalCompact F (m + 1))).index : ℂ) else 0)
    (D : Distribution (B.Levi F))
    (hD : ∀ l : B.Levi F, B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ)
    (hB : ∃ j, ¬ e ∣ B.size j) :
    D (normalizedParabolicConstantTerm F B φ) = 0 := by
  obtain ⟨j, hj⟩ := hB
  rw [distribution_constantTerm_eq_sum_periodic hϖ α hN B hde φ hφ D hD]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [piTensor_eq_zero _ j ?_, map_zero]
  refine ite_eq_right fun hp => hj ?_
  obtain ⟨hanti, hbd⟩ := antitone_restrictedJumps w.2 j
  obtain ⟨-, s', hs', -⟩ := chainCoset_eq_rotationCoset hϖ hanti
    (T := (repeatShape α e (m + 1) hN).length) (e := e) (τ := α.length)
    rfl (fun a => (hbd a).1) (fun a => (hbd a).2) hp (B.positive j)
  exact ⟨s', hs'.symm⟩

open Classical in
/-- **Lemma IV 3 (i).** For `B = e μ`, `D(φ^P)` is the sum over the tables `a ∈ M(α, μ)` of
`D(⊗_j f_{a,j})`, where `f_{a,j}` is the rotation test of the shape `(a_j)^e` with exponent
`d μ_j`. -/
theorem distribution_constantTerm_eq_sum_tables {s k e : ℕ} (α : BlockShape s)
    (μ : BlockShape k) (hN : e * s = m + 1) (hk : e * k = m + 1) (he : 0 < e) {d : ℤ}
    (hde : IsCoprime d (e : ℤ))
    [MeasurableSpace ((scaleShape μ e (m + 1) hk he).unipotentRadical F)]
    [BorelSpace ((scaleShape μ e (m + 1) hk he).unipotentRadical F)]
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) then
      (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
        (standardMaximalCompact F (m + 1))).index : ℂ) else 0)
    (D : Distribution ((scaleShape μ e (m + 1) hk he).Levi F))
    (hD : ∀ l : (scaleShape μ e (m + 1) hk he).Levi F,
      (scaleShape μ e (m + 1) hk he).leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) :
    D (normalizedParabolicConstantTerm F (scaleShape μ e (m + 1) hk he) φ) =
      ∑ a : Tables α μ, D (SchwartzBruhat.piTensor fun j =>
        rotationCosetTest hϖ (periodicShape α μ a e j) (d * μ.size j)) := by
  rw [distribution_constantTerm_eq_sum_periodic hϖ α hN _ hde φ hφ D hD,
    ← Finset.sum_filter_of_ne (s := Finset.univ)
      (p := fun w : MinimalRepresentatives (scaleShape μ e (m + 1) hk he)
        (repeatShape α e (m + 1) hN) =>
        ∀ i, IsPeriodicBlock _ (repeatShape α e (m + 1) hN) α.length w.val i) ?_]
  · symm
    refine Finset.sum_bij
      (fun a _ => (tablesEquiv _ _).symm (extendTable α μ hN hk he a)) ?_ ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      rw [isPeriodicBlock_iff, Equiv.apply_symm_apply]
      exact fun r => extendTable_periodic α μ hN hk he a r i
    · intro a _ a' _ h
      exact extendTable_injective α μ hN hk he ((tablesEquiv _ _).symm.injective h)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hb : ∀ i j, (tablesEquiv _ _ w).1 i j =
          (tablesEquiv _ _ w).1 ⟨i % α.length, (Nat.mod_le _ _).trans_lt i.isLt⟩ j :=
        fun i j => (isPeriodicBlock_iff α hN _ w j).mp (hw j) i
      refine ⟨restrictTable α μ hN hk he (tablesEquiv _ _ w) hb, Finset.mem_univ _, ?_⟩
      rw [extendTable_restrictTable, Equiv.symm_apply_apply]
    · intro a _
      obtain ⟨w, hw⟩ : ∃ w, w = (tablesEquiv (scaleShape μ e (m + 1) hk he)
          (repeatShape α e (m + 1) hN)).symm (extendTable α μ hN hk he a) := ⟨_, rfl⟩
      rw [← hw]
      have hwt : tablesEquiv _ _ w = extendTable α μ hN hk he a := by
        rw [hw, Equiv.apply_symm_apply]
      congr 2
      funext j
      have hp : IsPeriodicBlock _ (repeatShape α e (m + 1) hN) α.length w.val j :=
        (isPeriodicBlock_iff α hN _ w j).mpr (by
          rw [hwt]
          exact fun r => extendTable_periodic α μ hN hk he a r j)
      have hdiv : (scaleShape μ e (m + 1) hk he).size j / e = μ.size j :=
        Nat.mul_div_cancel_left _ he
      have hcol : (fun r => blockTable _ (repeatShape α e (m + 1) hN) w.val r j) =
          periodicColumn α μ a e j := by
        funext r
        change (tablesEquiv _ _ w).1 r j = _
        rw [hwt]
        rfl
      have hshape : levelShape (restrictedJumps _ (repeatShape α e (m + 1) hN) w.val j) =
          periodicShape α μ a e j :=
        (congrArg levelShape (restrictedJumps_eq_stepJumps w.2 j)).trans
          (genShape_congr hcol _ _)
      rw [ite_eq_left hp, hshape, hdiv]
  · intro w _ hw i
    by_contra hp
    exact hw (by rw [piTensor_eq_zero _ i (ite_eq_right hp), map_zero])

end Main

end RotationCosetTables

universe u

open RotationCosetTables

open Classical in
/-- **The constant term of a rotation coset as a sum over tables** (Waldspurger, lemma IV 3). Let
`F` be a nonarchimedean local field with uniformizer `ϖ`, `K_n = GL_n(𝒪_F)` and `ζ_n` the Iwahori
rotation of `GL_n(F)` (`blockRotation hϖ n`; `ζ_{m+1} = iwahoriRotation hϖ m`).

* The rotation test `rotationCosetTest hϖ X k` on `GL_N(F)` is `[K_N : K_N ∩ I_X]` on
  `ζ_N^k I_X` and `0` elsewhere, where `I_X = J0 F (blkOf X)`.
* (i) Let `e s = m + 1`, `e k = m + 1`, `d` coprime to `e`, `C = α^e` for a block shape `α` of `s`,
  `μ` a block shape of `k` and `B = e μ` (`scaleShape`). If `φ(x) = [K : K ∩ I_C]` for
  `ζ^{-d s} x ∈ I_C` and `0` otherwise, and `D` is a linear form on the Levi subgroup `L` of
  `P(B)` invariant under conjugation by `L ∩ K`, then `D(φ^P)` is the sum over the tables
  `a ∈ Tables α μ` of `D(⊗_j f_{a,j})`, where `f_{a,j}` is the rotation test on `GL_{e μ_j}(F)`
  of the shape `(a_j)^e` with zero parts removed (`periodicShape α μ a e j`) and exponent
  `d μ_j`.
* (ii) Under the same hypotheses with an arbitrary block shape `B` of `m + 1`, if some part of
  `B` is not divisible by `e`, then `D(φ^P) = 0`. -/
def RotationCosetTablesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ),
    (∀ {N : ℕ} (X : BlockShape N) (k : ℤ) (x : GeneralLinear N F),
      rotationCosetTest hϖ X k x =
        if (blockRotation hϖ N ^ k)⁻¹ * x ∈ J0 F (blkOf X) then
          (((J0 F (blkOf X)).relIndex (standardMaximalCompact F N) : ℕ) : ℂ) else 0) ∧
    (∀ {m s k e : ℕ} (α : BlockShape s) (μ : BlockShape k) (hN : e * s = m + 1)
      (hk : e * k = m + 1) (he : 0 < e) {d : ℤ}, IsCoprime d (e : ℤ) →
      ∀ [MeasurableSpace (standardMaximalCompact F (m + 1))]
        [BorelSpace (standardMaximalCompact F (m + 1))]
        [MeasurableSpace ((scaleShape μ e (m + 1) hk he).unipotentRadical F)]
        [BorelSpace ((scaleShape μ e (m + 1) hk he).unipotentRadical F)]
        (φ : SchwartzBruhat (GeneralLinear (m + 1) F)),
      (∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
          J0 F (blkOf (repeatShape α e (m + 1) hN)) then
        (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
          (standardMaximalCompact F (m + 1))).index : ℂ) else 0) →
      ∀ D : Distribution ((scaleShape μ e (m + 1) hk he).Levi F),
      (∀ l : (scaleShape μ e (m + 1) hk he).Levi F,
        (scaleShape μ e (m + 1) hk he).leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
        ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
      D (normalizedParabolicConstantTerm F (scaleShape μ e (m + 1) hk he) φ) =
        ∑ a : Tables α μ, D (SchwartzBruhat.piTensor fun j =>
          rotationCosetTest hϖ (periodicShape α μ a e j) (d * μ.size j))) ∧
    ∀ {m s e : ℕ} (α : BlockShape s) (hN : e * s = m + 1) (B : BlockShape (m + 1)) {d : ℤ},
      IsCoprime d (e : ℤ) →
      ∀ [MeasurableSpace (standardMaximalCompact F (m + 1))]
        [BorelSpace (standardMaximalCompact F (m + 1))]
        [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
        (φ : SchwartzBruhat (GeneralLinear (m + 1) F)),
      (∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
          J0 F (blkOf (repeatShape α e (m + 1) hN)) then
        (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
          (standardMaximalCompact F (m + 1))).index : ℂ) else 0) →
      ∀ D : Distribution (B.Levi F),
      (∀ l : B.Levi F, B.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
        ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
      (∃ j, ¬ e ∣ B.size j) → D (normalizedParabolicConstantTerm F B φ) = 0

theorem rotationCosetTables : RotationCosetTablesStatement.{u} :=
  fun _ _ _ _ _ _ hϖ =>
    ⟨fun X k x => rotationCosetTest_apply hϖ X k x,
      fun α μ hN hk he _ hde _ _ _ _ φ hφ D hD =>
        distribution_constantTerm_eq_sum_tables hϖ α μ hN hk he hde φ hφ D hD,
      fun α hN B _ hde _ _ _ _ φ hφ D hD hB =>
        distribution_constantTerm_eq_zero hϖ α hN B hde φ hφ D hD hB⟩

end Langlands.BaseChange
