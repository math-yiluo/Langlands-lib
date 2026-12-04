import Langlands.Covering.KazhdanPatterson.MatsumotoAction
import Langlands.Covering.KazhdanPatterson.TypeASteinbergLifting

/-!
# Root elements in Matsumoto's extension

For a positive root `(a, b)`, `a < b`, the root element `e_{ab}(t)` lifts to Matsumoto's
extension group `ext c m` as left multiplication by the upper unipotent matrix `e_{ab}(t)`.
For a negative root it lifts as a conjugate of a positive one by a lift of a monomial matrix
with permutation `(a b)`. These lifts are additive and equivariant for the lifts of the
diagonal torus, so by the lifting theorem `TypeALifting.satisfiesSteinbergRelations` they
satisfy the Steinberg relations, provided `m ≠ 1` (the higher-rank relations of
`typeASteinbergData m`) and the field has an element other than `0` and `1`. The final
application takes `m = r + 2`.
-/

noncomputable section

open scoped Classical

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Equiv TorusExt MSet
open Covering.BrylinskiDeligne
open GeneralLinear (monomialRepresentative upperUnipotent transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)
open Matrix.SpecialLinearGroup (toGL)

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {c : SteinbergSymbol F A} {m : ℕ}

local notation "U" m => upperUnipotent (m + 1) F

/-! ### Preliminaries -/

theorem satisfiesSteinbergRelations_map {ι : Type*} {D : SteinbergPresentationData ι}
    {G H : Type*} [Group G] [Group H] (f : G →* H) {x : ι → F → G}
    (hx : D.SatisfiesSteinbergRelations x) :
    D.SatisfiesSteinbergRelations (fun α t => f (x α t)) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun α s t => by simp only [← map_mul, h1], ?_⟩
  revert h2
  cases D.rank
  · intro h2 α a u
    have := congrArg f (h2 α a u)
    simpa only [map_mul, SteinbergPresentationData.map_weylWord] using this
  · intro h2 α β h t u
    have := congrArg f (h2 α β h t u)
    simpa only [map_commutatorElement, SteinbergPresentationData.map_commutatorProduct]
      using this

theorem monomial_mul_transvectionUnit (σ : Perm (Fin (m + 1))) (μ : Fin (m + 1) → Fˣ)
    {p q : Fin (m + 1)} (hpq : p ≠ q) (y : F) {a b : Fin (m + 1)} (hab : a ≠ b)
    (ha : σ p = a) (hb : σ q = b) :
    monomialRepresentative σ μ * transvectionUnit p q hpq y =
      transvectionUnit a b hab (((μ p / μ q : Fˣ) : F) * y) * monomialRepresentative σ μ := by
  subst ha hb
  have h := monomialRepresentative_conj_transvectionUnit σ μ hpq y
  calc monomialRepresentative σ μ * transvectionUnit p q hpq y =
        (monomialRepresentative σ μ * transvectionUnit p q hpq y *
          (monomialRepresentative σ μ)⁻¹) * monomialRepresentative σ μ := by group
    _ = _ := by rw [h]

theorem diag_conj_transvectionUnit (δ : Fin (m + 1) → Fˣ) {a b : Fin (m + 1)} (hab : a ≠ b)
    (z : F) :
    diagonalUnits δ * transvectionUnit a b hab z * (diagonalUnits δ)⁻¹ =
      transvectionUnit a b hab (((δ a / δ b : Fˣ) : F) * z) := by
  rw [diagonalUnits_eq, monomial_mul_transvectionUnit 1 δ hab z hab rfl rfl, mul_inv_cancel_right]

theorem monomial_inv_conj_diag (σ : Perm (Fin (m + 1))) (μ δ : Fin (m + 1) → Fˣ) :
    (monomialRepresentative σ μ)⁻¹ * diagonalUnits δ * monomialRepresentative σ μ =
      diagonalUnits (fun i => δ (σ i)) := by
  ext i j
  rw [← entry_apply, ← entry_apply, monomial_inv_conj_apply, diagonalUnits_apply,
    diagonalUnits_apply]
  by_cases h : i = j
  · subst h
    have := (μ i).ne_zero
    simp only [ite_true, Units.val_inv_eq_inv_val]
    field_simp
  · simp [h, σ.injective.ne h]

/-! ### The lifts -/

/-- The root matrix `e_α(t)` in `GL_{m+1}(F)`. -/
def rootGL (α : TypeARoot (m + 1)) (t : F) : GeneralLinear (m + 1) F := toGL (typeARootPoint α t)

theorem rootGL_eq (α : TypeARoot (m + 1)) (t : F) :
    rootGL α t = transvectionUnit α.val.1 α.val.2 α.property t := Units.ext rfl

theorem rootGL_rel : (typeASteinbergData m).SatisfiesSteinbergRelations (rootGL (F := F)) :=
  satisfiesSteinbergRelations_map toGL typeARootPoint_satisfiesSteinberg

/-- Left multiplication by an upper unipotent matrix, in the extension group. -/
def muE (t₀ : U m) : ext c m := ⟨muP t₀, muP_mem t₀⟩

/-- The torus extension acting on the left, in the extension group. -/
def lamE (k : TorusExt c (m + 1)) : ext c m := ⟨lamP k, lamP_mem k⟩

theorem muE_mul (t₀ t₁ : U m) : muE (c := c) (t₀ * t₁) = muE t₀ * muE t₁ := by
  apply Subtype.ext
  ext1 x
  exact (mu_mu t₀ t₁ x).symm

theorem lamE_mul (k k' : TorusExt c (m + 1)) : lamE (k * k') = lamE k * lamE k' :=
  Subtype.ext (lamP_mul k k')

theorem tv_mul {a b : Fin (m + 1)} (hab : a < b) (s t : F) :
    tv hab s * tv hab t = tv hab (s + t) :=
  Subtype.ext (transvectionUnit_mul_same hab.ne s t)

theorem lamE_conj_muE (k : TorusExt c (m + 1)) (t₀ : U m) :
    lamE k * muE t₀ * (lamE k)⁻¹ = muE ⟨_, diag_conj_mem k.d t₀⟩ := by
  apply Subtype.ext
  ext1 x
  apply ext'
  · change diagonalUnits k.d * (t₀.val * (diagonalUnits (k⁻¹).d * x.1.1)) =
      diagonalUnits k.d * t₀.val * (diagonalUnits k.d)⁻¹ * x.1.1
    rw [TorusExt.inv_d, map_inv]
    group
  · change lmul k (lmul k⁻¹ x.1.2) = x.1.2
    rw [lmul_lmul, mul_inv_cancel, lmul_one]

theorem lamE_conj_muE_tv (k : TorusExt c (m + 1)) {a b : Fin (m + 1)} (hab : a < b) (z : F) :
    lamE k * muE (tv hab z) * (lamE k)⁻¹ = muE (tv hab (((k.d a / k.d b : Fˣ) : F) * z)) := by
  rw [lamE_conj_muE]
  congr 1
  apply Subtype.ext
  exact diag_conj_transvectionUnit k.d hab.ne z

variable (c m) in
theorem exists_swapLift (a b : Fin (m + 1)) :
    ∃ g : ext c m, ∃ d : Fin (m + 1) → Fˣ, psi c m g = monomialRepresentative (swap a b) d :=
  exists_mem_psi_monomial (swap a b)

variable (c m) in
/-- A lift of a monomial matrix with permutation `(a b)`. -/
def swapLift (a b : Fin (m + 1)) : ext c m := Classical.choose (exists_swapLift c m a b)

variable (c m) in
/-- The column scalars of `Ψ (swapLift a b)`. -/
def swapScal (a b : Fin (m + 1)) : Fin (m + 1) → Fˣ :=
  Classical.choose (Classical.choose_spec (exists_swapLift c m a b))

theorem psi_swapLift (a b : Fin (m + 1)) :
    psi c m (swapLift c m a b) = monomialRepresentative (swap a b) (swapScal c m a b) :=
  Classical.choose_spec (Classical.choose_spec (exists_swapLift c m a b))

variable (c) in
/-- The lift of the root element `e_α(t)` to the extension group. -/
def rootLift (α : TypeARoot (m + 1)) (t : F) : ext c m :=
  if h : α.val.1 < α.val.2 then muE (tv h t)
  else swapLift c m α.val.1 α.val.2 *
    muE (tv (lt_of_le_of_ne (not_lt.mp h) α.property.symm)
      (((swapScal c m α.val.1 α.val.2 α.val.1 / swapScal c m α.val.1 α.val.2 α.val.2 : Fˣ) : F) *
        t)) * (swapLift c m α.val.1 α.val.2)⁻¹

theorem psi_rootLift (α : TypeARoot (m + 1)) (t : F) : psi c m (rootLift c α t) = rootGL α t := by
  rw [rootGL_eq, rootLift]
  split_ifs with h
  · exact psi_muP _
  · rw [map_mul, map_mul, map_inv, psi_swapLift]
    rw [show psi c m (muE _) = _ from psi_muP _]
    simp only [tv]
    rw [monomial_mul_transvectionUnit (swap α.val.1 α.val.2) _ α.property.symm _ α.property
      (swap_apply_right _ _) (swap_apply_left _ _), mul_inv_cancel_right]
    congr 1
    have h1 := (swapScal c m α.val.1 α.val.2 α.val.1).ne_zero
    have h2 := (swapScal c m α.val.1 α.val.2 α.val.2).ne_zero
    simp only [Units.val_div_eq_div_val]
    field_simp

theorem rootLift_add (α : TypeARoot (m + 1)) (s t : F) :
    rootLift c α s * rootLift c α t = rootLift c α (s + t) := by
  unfold rootLift
  split_ifs with h
  · rw [← muE_mul, tv_mul]
  · simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (muE _), ← muE_mul, tv_mul, mul_add]

theorem rootLift_central {z : ext c m} (hz : psi c m z = 1) : z ∈ Subgroup.center (ext c m) := by
  obtain ⟨a, ha⟩ := eq_lamP_ofA_of_psi z.2 hz
  refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext ?_
  change (g : Perm (MSet c m)) * z = z * g
  rw [ha]
  exact (lamP_ofA_comm a g.2).symm

theorem swapLift_conj_lamE (a b : Fin (m + 1)) (k : TorusExt c (m + 1)) :
    ∃ k' : TorusExt c (m + 1), k'.d = (fun i => k.d (swap a b i)) ∧
      (swapLift c m a b)⁻¹ * lamE k * swapLift c m a b = lamE k' := by
  set g := (swapLift c m a b)⁻¹ * lamE k * swapLift c m a b
  have hpsi : ((g : Perm (MSet c m)) (base c m)).1.1 =
      diagonalUnits (fun i => k.d (swap a b i)) := by
    change psi c m g = _
    simp only [g, map_mul, map_inv, psi_swapLift]
    rw [show psi c m (lamE k) = diagonalUnits k.d from psi_lamP k, monomial_inv_conj_diag]
  obtain ⟨k', hk', hg⟩ := eq_lamP_of_psi_diag g.2 _ hpsi
  exact ⟨k', hk', Subtype.ext hg⟩

theorem rootLift_torus (δ : Fin (m + 1) → Fˣ) : ∃ g : ext c m, ∀ α t,
    g * rootLift c α t * g⁻¹ = rootLift c α ((δ α.val.1 : F) / δ α.val.2 * t) := by
  refine ⟨lamE ⟨δ, 0⟩, fun α t => ?_⟩
  unfold rootLift
  split_ifs with h
  · rw [lamE_conj_muE_tv]
    congr 2
    simp [Units.val_div_eq_div_val]
  · obtain ⟨k', hk', hconj⟩ := swapLift_conj_lamE (c := c) α.val.1 α.val.2 ⟨δ, 0⟩
    set g := swapLift c m α.val.1 α.val.2
    have hba : α.val.2 < α.val.1 := lt_of_le_of_ne (not_lt.mp h) α.property.symm
    set ρ : F := ((swapScal c m α.val.1 α.val.2 α.val.1 /
      swapScal c m α.val.1 α.val.2 α.val.2 : Fˣ) : F)
    have e : lamE ⟨δ, 0⟩ * g = g * lamE k' := by
      rw [← hconj]; group
    calc lamE ⟨δ, 0⟩ * (g * muE (tv hba (ρ * t)) * g⁻¹) * (lamE ⟨δ, 0⟩)⁻¹
        = (lamE ⟨δ, 0⟩ * g) * muE (tv hba (ρ * t)) * (lamE ⟨δ, 0⟩ * g)⁻¹ := by group
      _ = g * (lamE k' * muE (tv hba (ρ * t)) * (lamE k')⁻¹) * g⁻¹ := by rw [e]; group
      _ = g * muE (tv hba (ρ * ((δ α.val.1 : F) / δ α.val.2 * t))) * g⁻¹ := by
        rw [lamE_conj_muE_tv, hk']
        congr 3
        dsimp only
        rw [swap_apply_left, swap_apply_right, Units.val_div_eq_div_val]
        ring_nf

theorem rootLift_liftData :
    TypeALifting.LiftData (psi c m) (rootGL (F := F) (m := m)) (rootLift c) where
  rel := rootGL_rel
  central := fun _ hz => rootLift_central hz
  lift := psi_rootLift
  add := rootLift_add
  torus := rootLift_torus

end Langlands.KazhdanPatterson.Matsumoto
