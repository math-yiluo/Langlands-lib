import Langlands.Endoscopy.Parameter.SimConjCancel
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Cancelling a common block under simultaneous conjugacy: proof -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix Module

universe x v u

namespace SimConjCancel

/-! ### Cancellation for modules of finite dimension -/

/-- **Fitting's lemma.** An endomorphism of a Noetherian and Artinian module having no
decomposition into two nonzero submodules is invertible or nilpotent. -/
theorem isUnit_or_isNilpotent {R I : Type*} [Ring R] [AddCommGroup I] [Module R I]
    [IsNoetherian R I] [IsArtinian R I]
    (hI : ∀ p q : Submodule R I, IsCompl p q → p = ⊥ ∨ q = ⊥) (f : Module.End R I) :
    IsUnit f ∨ IsNilpotent f := by
  obtain ⟨n, hn, hn1⟩ :=
    (f.eventually_isCompl_ker_pow_range_pow.and (Filter.eventually_ge_atTop 1)).exists
  rcases hI _ _ hn with h | h
  · left
    rw [Module.End.isUnit_iff]
    refine IsArtinian.bijective_of_injective_endomorphism f ?_
    have hinj : Function.Injective (f ^ n) := LinearMap.ker_eq_bot.mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [pow_succ, Module.End.coe_mul] at hinj
    exact hinj.of_comp
  · right
    exact ⟨n, LinearMap.range_eq_bot.mp h⟩

/-- **Cancelling a summand with local endomorphism ring.** If `V × I ≃ W × I` and the
finite-dimensional module `I` has no decomposition into two nonzero submodules, then
`V ≃ W`. -/
theorem cancel_indec (K : Type*) {R V W I : Type*} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower K R W] [FiniteDimensional K W]
    [AddCommGroup I] [Module K I] [Module R I] [IsScalarTower K R I] [FiniteDimensional K I]
    (hI : ∀ p q : Submodule R I, IsCompl p q → p = ⊥ ∨ q = ⊥) (φ : (V × I) ≃ₗ[R] (W × I)) :
    Nonempty (V ≃ₗ[R] W) := by
  have : IsNoetherian R I := isNoetherian_of_tower K inferInstance
  have : IsArtinian R I := isArtinian_of_tower K inferInstance
  -- the entries of `φ` and of `φ⁻¹` landing in `I`
  let α : Module.End R I := LinearMap.snd R W I ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inr R V I
  let β : V →ₗ[R] I := LinearMap.snd R W I ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inl R V I
  let α' : Module.End R I :=
    LinearMap.snd R V I ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.inr R W I
  let γ' : I →ₗ[R] V := LinearMap.fst R V I ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.inr R W I
  have hφ : ∀ (v : V) (i : I), φ (v, i) = φ (v, 0) + φ (0, i) := by
    intro v i
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have key : α * α' + β ∘ₗ γ' = 1 := by
    ext i
    have h := congrArg Prod.snd (φ.apply_symm_apply (0, i))
    rw [← Prod.mk.eta (p := φ.symm (0, i)), hφ, Prod.snd_add] at h
    simpa [α, α', β, γ', add_comm] using h
  -- an endomorphism `y` making the corner `α + β y` invertible
  obtain ⟨y, hy⟩ : ∃ y : I →ₗ[R] V, IsUnit (α + β ∘ₗ y) := by
    rcases isUnit_or_isNilpotent hI (α * α') with h | h
    · refine ⟨0, ?_⟩
      rw [LinearMap.comp_zero, add_zero, Module.End.isUnit_iff]
      rw [Module.End.isUnit_iff, Module.End.coe_mul] at h
      exact IsNoetherian.bijective_of_surjective_endomorphism α h.2.of_comp
    · have hg : IsUnit (β ∘ₗ γ') := by
        have : β ∘ₗ γ' = 1 - α * α' := by rw [← key]; abel
        rw [this]
        exact h.isUnit_one_sub
      obtain ⟨g, hg⟩ := hg
      refine ⟨γ' ∘ₗ ((g⁻¹ : (Module.End R I)ˣ) : Module.End R I) ∘ₗ (1 - α), ?_⟩
      have e1 : β ∘ₗ (γ' ∘ₗ ((g⁻¹ : (Module.End R I)ˣ) : Module.End R I) ∘ₗ (1 - α)) =
          (β ∘ₗ γ') * ((g⁻¹ : (Module.End R I)ˣ) : Module.End R I) * (1 - α) := rfl
      rw [e1, ← hg, Units.mul_inv, one_mul, add_sub_cancel]
      exact isUnit_one
  obtain ⟨u, hu⟩ := hy
  have hu' : ∀ i, (φ (y i, i)).2 = (u : Module.End R I) i := by
    intro i
    rw [hu, hφ, Prod.snd_add]
    simp [α, β, add_comm]
  have huinv : ∀ i, (u : Module.End R I) (((u⁻¹ : (Module.End R I)ˣ) : Module.End R I) i) = i := by
    intro i
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  -- the Schur complement of the invertible corner
  let j : V →ₗ[R] I := ((u⁻¹ : (Module.End R I)ˣ) : Module.End R I) ∘ₗ β
  let s : V →ₗ[R] W := LinearMap.fst R W I ∘ₗ φ.toLinearMap ∘ₗ
    (LinearMap.inl R V I - (LinearMap.prod y LinearMap.id) ∘ₗ j)
  have hs_apply : ∀ v, s v = (φ ((v, 0) - (y (j v), j v))).1 := fun v => rfl
  have hs : Function.Injective s := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : (φ ((v, 0) - (y (j v), j v))).1 = 0 := by rw [← hs_apply]; exact hv
    have h2 : (φ ((v, 0) - (y (j v), j v))).2 = 0 := by
      rw [map_sub, Prod.snd_sub, hu']
      simp only [j, LinearMap.comp_apply, huinv]
      simp [β]
    have h0 : φ ((v, 0) - (y (j v), j v)) = 0 := Prod.ext h1 h2
    rw [LinearEquiv.map_eq_zero_iff] at h0
    have hj : j v = 0 := by
      have := congrArg Prod.snd h0
      simpa using this
    have := congrArg Prod.fst h0
    simpa [hj, sub_eq_zero] using this
  have hrank : finrank K V = finrank K W := by
    have h := (φ.restrictScalars K).finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod] at h
    omega
  have hsurj : Function.Surjective s :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := s.restrictScalars K)).mp hs
  exact ⟨LinearEquiv.ofBijective s ⟨hs, hsurj⟩⟩

/-- **Cancellation of a common summand.** For modules of finite dimension over `K`,
`V × U ≃ W × U` implies `V ≃ W`. The proof is by strong induction on the dimension of `U`. -/
theorem cancel (K : Type*) {R : Type*} [Field K] [Ring R] [Algebra K R] (N : ℕ)
    {V W U : Type u}
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower K R W] [FiniteDimensional K W]
    [AddCommGroup U] [Module K U] [Module R U] [IsScalarTower K R U] [FiniteDimensional K U]
    (hN : finrank K U = N) (φ : (V × U) ≃ₗ[R] (W × U)) : Nonempty (V ≃ₗ[R] W) := by
  induction N using Nat.strong_induction_on generalizing V W U with
  | _ N ih =>
  by_cases hU : ∀ p q : Submodule R U, IsCompl p q → p = ⊥ ∨ q = ⊥
  · exact cancel_indec K hU φ
  · simp only [not_forall, not_or] at hU
    obtain ⟨p, q, hpq, hp, hq⟩ := hU
    have hfin : ∀ r : Submodule R U, FiniteDimensional K r := fun r =>
      Module.Finite.of_injective (r.subtype.restrictScalars K) Subtype.val_injective
    have hpos : ∀ r : Submodule R U, r ≠ ⊥ → 0 < finrank K r := by
      intro r hr
      have := hfin r
      obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff r).mp hr
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, hz⟩, by simpa using hz0⟩
    have := hfin p
    have := hfin q
    have hsum : finrank K p + finrank K q = N := by
      rw [← hN, ← Module.finrank_prod]
      exact ((Submodule.prodEquivOfIsCompl p q hpq).restrictScalars K).finrank_eq
    have hp0 := hpos p hp
    have hq0 := hpos q hq
    let eU : U ≃ₗ[R] (p × q) := (Submodule.prodEquivOfIsCompl p q hpq).symm
    let eV : (V × U) ≃ₗ[R] ((V × p) × q) :=
      (LinearEquiv.prodCongr (LinearEquiv.refl R V) eU).trans
        (LinearEquiv.prodAssoc R V p q).symm
    let eW : (W × U) ≃ₗ[R] ((W × p) × q) :=
      (LinearEquiv.prodCongr (LinearEquiv.refl R W) eU).trans
        (LinearEquiv.prodAssoc R W p q).symm
    obtain ⟨ψ⟩ := ih (finrank K q) (by omega) rfl (eV.symm.trans (φ.trans eW))
    exact ih (finrank K p) (by omega) rfl ψ

/-! ### Families of matrices as modules over the free algebra -/

/-- The coordinate space `m → ℂ` as a module over the free algebra `ℂ⟨X⟩`, the generator `t`
acting by the matrix `A t`. -/
def FamilyModule {X : Type x} {m : Type v} [Fintype m] (_A : X → Matrix m m ℂ) : Type v :=
  m → ℂ

namespace FamilyModule

variable {X : Type x} {m : Type v} [Fintype m] (A : X → Matrix m m ℂ)

instance : AddCommGroup (FamilyModule A) := inferInstanceAs (AddCommGroup (m → ℂ))

instance : Module ℂ (FamilyModule A) := inferInstanceAs (Module ℂ (m → ℂ))

instance : FiniteDimensional ℂ (FamilyModule A) :=
  inferInstanceAs (FiniteDimensional ℂ (m → ℂ))

/-- The identification of `FamilyModule A` with the coordinate space. -/
def ofFun : (m → ℂ) ≃ₗ[ℂ] FamilyModule A := LinearEquiv.refl ℂ (m → ℂ)

/-- The algebra homomorphism `ℂ⟨X⟩ → End(ℂ^m)` sending the generator `t` to `A t`. -/
def action : FreeAlgebra ℂ X →ₐ[ℂ] Module.End ℂ (m → ℂ) :=
  FreeAlgebra.lift ℂ fun t => (A t).mulVecLin

instance : Module (FreeAlgebra ℂ X) (FamilyModule A) :=
  Module.compHom (m → ℂ) (action A).toRingHom

theorem smul_ofFun (r : FreeAlgebra ℂ X) (w : m → ℂ) :
    r • ofFun A w = ofFun A (action A r w) := rfl

theorem ι_smul_ofFun (t : X) (w : m → ℂ) :
    FreeAlgebra.ι ℂ t • ofFun A w = ofFun A (A t *ᵥ w) := by
  rw [smul_ofFun, action, FreeAlgebra.lift_ι_apply, Matrix.mulVecLin_apply]

instance : IsScalarTower ℂ (FreeAlgebra ℂ X) (FamilyModule A) where
  smul_assoc c r z := by
    obtain ⟨w, rfl⟩ := (ofFun A).surjective z
    rw [smul_ofFun, smul_ofFun, map_smul, LinearMap.smul_apply, LinearEquiv.map_smul]

theorem finrank_eq : finrank ℂ (FamilyModule A) = Fintype.card m :=
  (ofFun A).finrank_eq.symm.trans (Module.finrank_fintype_fun_eq_card ℂ)

end FamilyModule

section Lift

variable {X : Type x} {M N : Type*} [AddCommGroup M] [Module ℂ M] [Module (FreeAlgebra ℂ X) M]
  [IsScalarTower ℂ (FreeAlgebra ℂ X) M] [AddCommGroup N] [Module ℂ N]
  [Module (FreeAlgebra ℂ X) N] [IsScalarTower ℂ (FreeAlgebra ℂ X) N]

/-- A complex linear map commuting with the action of the generators commutes with the action
of the whole free algebra. -/
theorem map_smul_of_ι (f : M →ₗ[ℂ] N)
    (hf : ∀ (t : X) (z : M), f (FreeAlgebra.ι ℂ t • z) = FreeAlgebra.ι ℂ t • f z)
    (r : FreeAlgebra ℂ X) (z : M) : f (r • z) = r • f z := by
  induction r using FreeAlgebra.induction generalizing z with
  | grade0 c => rw [algebraMap_smul, algebraMap_smul, map_smul]
  | grade1 t => exact hf t z
  | mul a b ha hb => rw [mul_smul, mul_smul, ha, hb]
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]

/-- A complex linear equivalence commuting with the generators, as an equivalence of modules
over the free algebra. -/
def liftEquiv (f : M ≃ₗ[ℂ] N)
    (hf : ∀ (t : X) (z : M), f (FreeAlgebra.ι ℂ t • z) = FreeAlgebra.ι ℂ t • f z) :
    M ≃ₗ[FreeAlgebra ℂ X] N :=
  { f with map_smul' := map_smul_of_ι f.toLinearMap hf }

end Lift

section Matrices

open FamilyModule

variable {X : Type x}

/-- Simultaneously conjugate families give isomorphic modules. -/
theorem nonempty_equiv_of_simConj {m n : Type v} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B) :
    Nonempty (FamilyModule A ≃ₗ[FreeAlgebra ℂ X] FamilyModule B) := by
  obtain ⟨e, P, hP⟩ := h
  let f₀ : (m → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
    (Matrix.toLinearEquiv' (P : Matrix m m ℂ) (Units.invertible P)).trans
      (LinearEquiv.funCongrLeft ℂ ℂ e)
  have hf₀ : ∀ w : m → ℂ, f₀ w = ((P : Matrix m m ℂ) *ᵥ w) ∘ e := fun w => rfl
  have key : ∀ t (w : m → ℂ), f₀ (A t *ᵥ w) = B t *ᵥ f₀ w := by
    intro t w
    rw [hf₀, hf₀, Matrix.mulVec_mulVec, hP t, ← Matrix.mulVec_mulVec, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
    funext i
    simp
  let f : FamilyModule A ≃ₗ[ℂ] FamilyModule B := ((ofFun A).symm.trans f₀).trans (ofFun B)
  have hf : ∀ w, f (ofFun A w) = ofFun B (f₀ w) := fun w => by
    simp only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨liftEquiv f fun t z => ?_⟩
  obtain ⟨w, rfl⟩ := (ofFun A).surjective z
  rw [ι_smul_ofFun, hf, hf, ι_smul_ofFun, key]

/-- The module of a block sum is the product of the modules of the blocks. -/
def blockEquiv {m k : Type v} [Fintype m] [Fintype k] (A : X → Matrix m m ℂ)
    (Q : X → Matrix k k ℂ) :
    FamilyModule (fun t => Matrix.fromBlocks (A t) 0 0 (Q t)) ≃ₗ[FreeAlgebra ℂ X]
      FamilyModule A × FamilyModule Q :=
  liftEquiv (((ofFun _).symm.trans (LinearEquiv.sumArrowLequivProdArrow m k ℂ ℂ)).trans
      ((ofFun A).prodCongr (ofFun Q))) fun t z => by
    obtain ⟨w, rfl⟩ := (ofFun _).surjective z
    rw [ι_smul_ofFun]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, Prod.smul_mk, ι_smul_ofFun]
    congr 2
    · ext i
      simp [Matrix.fromBlocks_mulVec]
      rfl
    · ext i
      simp [Matrix.fromBlocks_mulVec]
      rfl

/-- Isomorphic modules of families on the same index type are simultaneously conjugate. -/
theorem simConj_of_equiv {m : Type v} [Fintype m] [DecidableEq m] {A A' : X → Matrix m m ℂ}
    (f : FamilyModule A ≃ₗ[FreeAlgebra ℂ X] FamilyModule A') : SimConj A A' := by
  let g : (m → ℂ) ≃ₗ[ℂ] (m → ℂ) :=
    ((ofFun A).trans (f.restrictScalars ℂ)).trans (ofFun A').symm
  have hfg : ∀ w, f (ofFun A w) = ofFun A' (g w) := fun w => by
    simp only [g, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.restrictScalars_apply]
  have hg : ∀ t (w : m → ℂ), g (A t *ᵥ w) = A' t *ᵥ g w := by
    intro t w
    have h1 := f.map_smul (FreeAlgebra.ι ℂ t) (ofFun A w)
    rw [ι_smul_ofFun, hfg, hfg, ι_smul_ofFun] at h1
    exact (ofFun A').injective h1
  let P : (Matrix m m ℂ)ˣ :=
    { val := LinearMap.toMatrix' (g : (m → ℂ) →ₗ[ℂ] (m → ℂ))
      inv := LinearMap.toMatrix' (g.symm : (m → ℂ) →ₗ[ℂ] (m → ℂ))
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  refine ⟨Equiv.refl m, P, fun t => ?_⟩
  rw [Matrix.reindex_refl_refl]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro w
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  change LinearMap.toMatrix' (g : (m → ℂ) →ₗ[ℂ] (m → ℂ)) *ᵥ (A t *ᵥ w) =
    A' t *ᵥ (LinearMap.toMatrix' (g : (m → ℂ) →ₗ[ℂ] (m → ℂ)) *ᵥ w)
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact hg t w

end Matrices

end SimConjCancel

open SimConjCancel in
/-- **Cancellation of a common block (Krull–Schmidt).** -/
theorem simConjCancel : SimConjCancelStatement.{x, v} := by
  intro X m n k _ _ _ _ _ _ A B Q h
  obtain ⟨φ⟩ := nonempty_equiv_of_simConj h
  obtain ⟨f⟩ := cancel ℂ (finrank ℂ (FamilyModule Q)) rfl
    ((blockEquiv A Q).symm.trans (φ.trans (blockEquiv B Q)))
  have hcard : Fintype.card n = Fintype.card m := by
    have := (f.restrictScalars ℂ).finrank_eq
    rw [FamilyModule.finrank_eq, FamilyModule.finrank_eq] at this
    exact this.symm
  let e : n ≃ m := Fintype.equivOfCardEq hcard
  obtain ⟨g⟩ := nonempty_equiv_of_simConj (SimConj.of_reindex e B)
  exact (simConj_of_equiv (f.trans g.symm)).trans (SimConj.of_reindex e B)

end Langlands.Endoscopy.Parameter
