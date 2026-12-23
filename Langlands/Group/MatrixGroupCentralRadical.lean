import Langlands.Group.MatrixGroupLieAlgebra
import Langlands.Algebra.LinearLieSemisimplicity
import Langlands.Algebra.NilpotentStableFlag

/-! # Matrix groups without normal unipotent subgroups have reductive Lie algebras -/

open Matrix NormedSpace Langlands.LinearLieGroup LieAlgebra LieModule
open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.Group.MatrixGroupLieAlgebra

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

variable (G : Subgroup (GL (Fin n) ℂ)) (hG : IsPolynomiallyDefined G)

/-- The Lie algebra of `G` acting on column vectors. -/
noncomputable def toEndHom : lieAlgebra G hG →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Mat ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)).toAlgHom.toLieHom.comp
    (lieAlgebra G hG).incl

theorem toEndHom_apply (x : lieAlgebra G hG) : toEndHom G hG x = Matrix.toLin' (x : Mat) :=
  rfl

/-- Every element of `⁅𝔤, rad 𝔤⁆` is a nilpotent matrix. -/
theorem isNilpotent_toLin'_of_mem_bracket_radical (x : lieAlgebra G hG)
    (hx : x ∈ ⁅(⊤ : LieIdeal ℂ (lieAlgebra G hG)), radical ℂ (lieAlgebra G hG)⁆) :
    IsNilpotent (Matrix.toLin' (x : Mat)) := by
  let := LieRingModule.compLieHom (Fin n → ℂ) (toEndHom G hG)
  have := LieModule.compLieHom (R := ℂ) (Fin n → ℂ) (toEndHom G hG)
  have h := Langlands.Algebra.isNilpotent_toEnd_of_mem_lie_radical (k := ℂ) (L := lieAlgebra G hG) _
    (Fin n → ℂ) rfl x hx
  have he : toEnd ℂ (lieAlgebra G hG) (Fin n → ℂ) x = Matrix.toLin' (x : Mat) :=
    LinearMap.ext fun _ => rfl
  rwa [he] at h

/-- A matrix lowers a descending flag `F` if it maps each step into the next. -/
def Lowers (F : ℕ → Submodule ℂ (Fin n → ℂ)) (B : Mat) : Prop :=
  ∀ t, ∀ v ∈ F t, B *ᵥ v ∈ F (t + 1)

/-- The matrices lowering a flag form a subspace. -/
def lowersSubmodule (F : ℕ → Submodule ℂ (Fin n → ℂ)) : Submodule ℂ Mat where
  carrier := {B | Lowers F B}
  add_mem' {A B} hA hB t v hv := by
    rw [Matrix.add_mulVec]
    exact (F (t + 1)).add_mem (hA t v hv) (hB t v hv)
  zero_mem' t v _ := by
    rw [Matrix.zero_mulVec]
    exact (F (t + 1)).zero_mem
  smul_mem' c B hB t v hv := by
    rw [Matrix.smul_mulVec]
    exact (F (t + 1)).smul_mem c (hB t v hv)

/-- The matrices preserving every step of a flag form a subspace. -/
def preservesSubmodule (F : ℕ → Submodule ℂ (Fin n → ℂ)) : Submodule ℂ Mat where
  carrier := {B | ∀ t, ∀ v ∈ F t, B *ᵥ v ∈ F t}
  add_mem' {A B} hA hB t v hv := by
    rw [Matrix.add_mulVec]
    exact (F t).add_mem (hA t v hv) (hB t v hv)
  zero_mem' t v _ := by
    rw [Matrix.zero_mulVec]
    exact (F t).zero_mem
  smul_mem' c B hB t v hv := by
    rw [Matrix.smul_mulVec]
    exact (F t).smul_mem c (hB t v hv)

variable {G hG}

section Flag

variable {F : ℕ → Submodule ℂ (Fin n → ℂ)} (hF : Antitone F)
include hF

theorem preserves_of_lowers {B : Mat} (hB : Lowers F B) : ∀ t, ∀ v ∈ F t, B *ᵥ v ∈ F t :=
  fun t v hv => hF (Nat.le_succ t) (hB t v hv)

omit hF in
theorem pow_mem_preserves {B : Mat} (hB : B ∈ preservesSubmodule F) (k : ℕ) :
    B ^ k ∈ preservesSubmodule F := by
  induction k with
  | zero => exact fun t v hv => by rwa [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro t v hv
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    exact ih t _ (hB t v hv)

theorem pow_succ_mem_lowers {B : Mat} (hB : Lowers F B) (k : ℕ) :
    B ^ (k + 1) ∈ lowersSubmodule F := by
  intro t v hv
  rw [pow_succ, ← Matrix.mulVec_mulVec]
  exact pow_mem_preserves (preserves_of_lowers hF hB) k (t + 1) _ (hB t v hv)

/-- If `B - 1` lowers the flag, then `B` preserves it. -/
theorem preserves_of_sub_one_lowers {B : Mat} (hB : Lowers F (B - 1)) :
    ∀ t, ∀ v ∈ F t, B *ᵥ v ∈ F t := by
  intro t v hv
  have h := preserves_of_lowers hF hB t v hv
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  simpa using (F t).add_mem h hv

theorem sub_one_lowers_mul {A B : Mat} (hA : Lowers F (A - 1)) (hB : Lowers F (B - 1)) :
    Lowers F (A * B - 1) := by
  intro t v hv
  have he : (A * B - 1) *ᵥ v = A *ᵥ ((B - 1) *ᵥ v) + (A - 1) *ᵥ v := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  rw [he]
  exact (F (t + 1)).add_mem (preserves_of_sub_one_lowers hF hA _ _ (hB t v hv)) (hA t v hv)

omit hF in
theorem pow_sub_one_mulVec_mem {B : Mat} (hB : Lowers F (B - 1)) (k : ℕ) :
    ∀ t, ∀ v ∈ F t, (B - 1) ^ k *ᵥ v ∈ F (t + k) := by
  induction k with
  | zero => exact fun t v hv => by rwa [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro t v hv
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← add_assoc]
    exact hB _ _ (ih t v hv)

end Flag

/-- **The Lie algebra of a matrix group without normal unipotent subgroups is reductive.** If `G`
is a connected polynomially defined subgroup of `GL_n(ℂ)` whose only normal subgroup consisting of
unipotent matrices is trivial, the radical of its complex Lie algebra is central. -/
theorem hasCentralRadical (hconn : IsConnected (G : Set (GL (Fin n) ℂ)))
    (hunip : ∀ N : Subgroup G, N.Normal →
      (∀ y ∈ N, IsNilpotent ((y : GL (Fin n) ℂ).val - 1)) → N = ⊥) :
    HasCentralRadical ℂ (lieAlgebra G hG) := by
  classical
  let L := lieAlgebra G hG
  let I : LieIdeal ℂ L := ⁅(⊤ : LieIdeal ℂ L), radical ℂ L⁆
  let f := toEndHom G hG
  let A : Submodule ℂ (Module.End ℂ (Fin n → ℂ)) :=
    (I : Submodule ℂ L).map (f : L →ₗ[ℂ] Module.End ℂ (Fin n → ℂ))
  have hlie : ∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ ∈ A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, -, rfl⟩
    refine ⟨⁅x, y⁆, ?_, f.map_lie x y⟩
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem (show x ∈ I from hx))
  have hnil : ∀ a ∈ A, IsNilpotent a := by
    rintro _ ⟨x, hx, rfl⟩
    exact isNilpotent_toLin'_of_mem_bracket_radical G hG x hx
  have hS : ∀ g ∈ Set.range f, ∀ a ∈ A, ⁅g, a⁆ ∈ A := by
    rintro _ ⟨y, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨⁅y, x⁆, I.lie_mem (show x ∈ I from hx), f.map_lie y x⟩
  obtain ⟨F, m, hF, hF0, hFm, hstepA, hstepS⟩ :=
    Langlands.Algebra.exists_stable_flag_of_isNilpotent A hlie hnil (Set.range f) hS
  -- Every element of the Lie algebra preserves the flag, hence so does its exponential.
  have hexp : ∀ Y ∈ L, exp Y ∈ preservesSubmodule F := by
    intro Y hY
    refine exp_mem_of_pow_mem _ (pow_mem_preserves ?_)
    intro t v hv
    exact hstepS t _ ⟨⟨Y, hY⟩, rfl⟩ v hv
  -- Hence every element of `G` preserves the flag.
  let K : Subgroup (GL (Fin n) ℂ) :=
    { carrier := {g | ∀ t, ∀ v ∈ F t, (g : Mat) *ᵥ v ∈ F t ∧ ((g⁻¹ : GL (Fin n) ℂ) : Mat) *ᵥ v ∈ F t}
      one_mem' := fun t v hv => by simpa using hv
      mul_mem' := fun {a b} ha hb t v hv => by
        refine ⟨?_, ?_⟩
        · rw [Units.val_mul, ← Matrix.mulVec_mulVec]
          exact (ha t _ (hb t v hv).1).1
        · rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
          exact (hb t _ (ha t v hv).2).2
      inv_mem' := fun {a} ha t v hv => by
        rw [inv_inv]
        exact ⟨(ha t v hv).2, (ha t v hv).1⟩ }
  have hGK : G ≤ K := by
    refine le_of_forall_expUnit_mem (hH := hG) hconn fun Y hY t v hv => ⟨?_, ?_⟩
    · rw [coe_expUnit]
      exact hexp Y hY t v hv
    · rw [coe_expUnit_inv]
      exact hexp (-Y) (L.neg_mem hY) t v hv
  -- The subgroup of `G` acting unipotently along the flag.
  let U' : Subgroup (GL (Fin n) ℂ) :=
    { carrier := {g | Lowers F ((g : Mat) - 1) ∧ Lowers F (((g⁻¹ : GL (Fin n) ℂ) : Mat) - 1)}
      one_mem' := by
        refine ⟨fun t v _ => ?_, fun t v _ => ?_⟩ <;>
          simp only [inv_one, Units.val_one, sub_self, Matrix.zero_mulVec] <;> exact zero_mem _
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · rw [Units.val_mul]
          exact sub_one_lowers_mul hF ha.1 hb.1
        · rw [_root_.mul_inv_rev, Units.val_mul]
          exact sub_one_lowers_mul hF hb.2 ha.2
      inv_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq, inv_inv]
        exact ⟨ha.2, ha.1⟩ }
  let U : Subgroup G := U'.comap G.subtype
  have hconjLowers : ∀ y ∈ G, ∀ u : GL (Fin n) ℂ, Lowers F ((u : Mat) - 1) →
      Lowers F (((y * u * y⁻¹ : GL (Fin n) ℂ) : Mat) - 1) := by
    intro y hy u hu t v hv
    have he : ((y * u * y⁻¹ : GL (Fin n) ℂ) : Mat) - 1 =
        (y : Mat) * ((u : Mat) - 1) * ((y⁻¹ : GL (Fin n) ℂ) : Mat) := by
      simp only [Units.val_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
    rw [he, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (hGK hy (t + 1) _ (hu t _ ((hGK hy) t v hv).2)).1
  have hUnormal : U.Normal := by
    refine ⟨fun u hu y => ⟨?_, ?_⟩⟩
    · exact hconjLowers y y.2 u hu.1
    · have hinv : ((y * u * y⁻¹ : G) : GL (Fin n) ℂ)⁻¹ =
          (y : GL (Fin n) ℂ) * ((u : GL (Fin n) ℂ)⁻¹) * (y : GL (Fin n) ℂ)⁻¹ := by
        simp [mul_assoc]
      change Lowers F ((((y * u * y⁻¹ : G) : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) - 1)
      rw [hinv]
      exact hconjLowers y y.2 _ hu.2
  have hUunip : ∀ y ∈ U, IsNilpotent ((y : GL (Fin n) ℂ).val - 1) := by
    intro y hy
    refine ⟨m, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
    have h := pow_sub_one_mulVec_mem hy.1 m 0 v (by rw [hF0]; trivial)
    rw [zero_add, hFm, Submodule.mem_bot] at h
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact h
  have hUbot := hunip U hUnormal hUunip
  -- The exponential of an element of `I` lies in `U`, so it is trivial.
  have hlowersI : ∀ x ∈ I, Lowers F ((x : L) : Mat) := by
    intro x hx t v hv
    have := hstepA t (f x) ⟨x, hx, rfl⟩ v hv
    rwa [toEndHom_apply, Matrix.toLin'_apply] at this
  have hexpI : ∀ x ∈ I, expUnit Mat ((x : L) : Mat) = 1 := by
    intro x hx
    have hmem : ∀ z ∈ I, Lowers F (((expUnit Mat ((z : L) : Mat) : GL (Fin n) ℂ) : Mat) - 1) :=
      fun z hz => by
        rw [coe_expUnit]
        exact exp_sub_one_mem_of_pow_mem (lowersSubmodule F)
          (pow_succ_mem_lowers hF (hlowersI z hz))
    have hinv : (expUnit Mat ((x : L) : Mat))⁻¹ = expUnit Mat (((-x : L)) : Mat) :=
      Units.ext (by rw [coe_expUnit_inv, coe_expUnit]; rfl)
    have hU : (⟨expUnit Mat ((x : L) : Mat), expUnit_mem x.2⟩ : G) ∈ U := by
      refine ⟨hmem x hx, ?_⟩
      change Lowers F ((((expUnit Mat ((x : L) : Mat))⁻¹ : GL (Fin n) ℂ) : Mat) - 1)
      rw [hinv]
      exact hmem (-x) (I.neg_mem hx)
    rw [hUbot, Subgroup.mem_bot] at hU
    exact congrArg Subtype.val hU
  have hI : ∀ x ∈ I, x = 0 := by
    intro x hx
    have hconst : ∀ t : ℝ, expUnit Mat (t • ((x : L) : Mat)) = 1 := by
      intro t
      have hmem : ((t : ℂ) • x) ∈ I := I.smul_mem _ hx
      have he : t • ((x : L) : Mat) = ((((t : ℂ) • x : L)) : Mat) := by
        ext i j
        simp [Complex.real_smul]
      rw [he]
      exact hexpI _ hmem
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((x : L) : Mat) 0
    have hd' : HasDerivAt (fun _ : ℝ => (1 : Mat)) (exp ((0 : ℝ) • ((x : L) : Mat)) *
        ((x : L) : Mat)) 0 :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        have := congrArg Units.val (hconst t)
        rw [coe_expUnit, Units.val_one] at this
        exact this.symm)
    have h0 := hd'.unique (hasDerivAt_const (0 : ℝ) (1 : Mat))
    rw [zero_smul, exp_zero, one_mul] at h0
    exact Subtype.ext h0
  refine hasCentralRadical_of_radical_le (R := ℂ) (L := L) fun r hr => ?_
  change r ∈ LieModule.maxTrivSubmodule ℂ L L
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  exact hI _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hr)

end Langlands.Group.MatrixGroupLieAlgebra
