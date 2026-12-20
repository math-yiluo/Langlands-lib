import Langlands.Endoscopy.Classical.ReflectionPure
import Langlands.Endoscopy.Classical.ReflectionMixed
import Langlands.Endoscopy.Classical.ReflectionRoots
import Mathlib.Data.Sym.Card

/-! # The two signed squares as local parameters -/
noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Parameter Parameter.LocalKind Matrix

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {k : ℕ}

/-- Fixed coordinates independent of the inducing representation and its twists. -/
def squareCoords (k : ℕ) (δ : ℂ) : square (Fin k) δ ≃ₗ[ℂ]
    (Fin (Module.finrank ℂ (square (Fin k) δ)) → ℂ) :=
  (Module.finBasis ℂ _).equivFun

/-- Inclusion of the signed square in the ordinary tensor product. -/
def squareInclusion (k : ℕ) (δ : ℂ) : (Fin (Module.finrank ℂ (square (Fin k) δ)) → ℂ) →ₗ[ℂ]
    (Fin (k*k) → ℂ) :=
  (flatten k k).toLinearMap ∘ₗ (square (Fin k) δ).subtype ∘ₗ (squareCoords k δ).symm.toLinearMap

variable (δ : ℂ) (φ : LRep nonarchimedean W k)

theorem squareInclusion_apply (Z : square (Fin k) δ) :
    squareInclusion k δ (squareCoords k δ Z) = flatten k k Z.val := by
  simp [squareInclusion]

def squareAction : Representation ℂ (LSource nonarchimedean W) (square (Fin k) δ) where
  toFun x :=
    { toFun := congrSquare (φ.val x).val
      map_add' := by intros; apply Subtype.ext; simp [congrSquare, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; apply Subtype.ext; simp [congrSquare] }
  map_one' := by
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    simp [congrSquare]
  map_mul' x y := by
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    simp [congrSquare, transpose_mul, Matrix.mul_assoc]

private theorem square_embed (x : LSource nonarchimedean W) (v) :
    squareInclusion k δ ((coordinateHom (squareCoords k δ) (squareAction δ φ) x).val *ᵥ v) =
      ((tensorL φ φ).val x).val *ᵥ squareInclusion k δ v := by
  obtain ⟨Z,rfl⟩ := (squareCoords k δ).surjective v
  rw [← coordinateHom_act, squareInclusion_apply, squareInclusion_apply]
  exact flatten_tensor (φ.val x).val (φ.val x).val Z.val

/-- Symmetric square for `δ = 1`, exterior square for `δ = -1`. -/
def squareL : LRep nonarchimedean W (Module.finrank ℂ (square (Fin k) δ)) :=
  ⟨coordinateHom (squareCoords k δ) (squareAction δ φ),
    isL_of_embedding _ (tensorL φ φ) (squareInclusion k δ)
      ((flatten k k).injective.comp (Subtype.val_injective.comp (squareCoords k δ).symm.injective))
      (square_embed δ φ)⟩

theorem squareL_act (x : LSource nonarchimedean W) (Z : square (Fin k) δ) :
    squareCoords k δ (congrSquare (φ.val x).val Z) =
      ((squareL δ φ).val x).val *ᵥ squareCoords k δ Z :=
  coordinateHom_act (squareCoords k δ) (squareAction δ φ) x Z

theorem squareL_twist (χ : W →ₜ* ℂˣ) :
    squareL δ (twistL χ φ) = twistL (χ ^ 2) (squareL δ φ) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨Z,rfl⟩ := (squareCoords k δ).surjective v
  rw [← squareL_act, twist_val, twist_val, Matrix.smul_mulVec, ← squareL_act, ← map_smul]
  apply congrArg (squareCoords k δ)
  apply Subtype.ext
  simp [congrSquare, pow_two, smul_smul]

/-- The differentiated tensor action in the signed subspace. -/
theorem squareL_monodromy (Z : square (Fin k) δ) :
    squareInclusion k δ (deligneMonodromy (squareL δ φ) *ᵥ squareCoords k δ Z) =
      flatten k k (deligneMonodromy φ * Z.val + Z.val * (deligneMonodromy φ)ᵀ) := by
  let A := LinearMap.toMatrix' (squareInclusion k δ)
  have ha (v) : A *ᵥ v = squareInclusion k δ v := by
    change toLin' A v = _
    rw [show toLin' A = squareInclusion k δ from toLin'_toMatrix' _]
  have h := deligneMonodromy_intertwine (squareL δ φ) (tensorL φ φ) A 1 (by
    intro z
    rw [one_mul]
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec, ← mulVec_mulVec, ha, ha]
    exact square_embed δ φ _ v)
  rw [one_smul] at h
  rw [← ha, mulVec_mulVec, h, ← mulVec_mulVec, ha, squareInclusion_apply,
    deligneMonodromy_tensorL, Matrix.add_mulVec, ← flatten_tensor, ← flatten_tensor,
    Matrix.one_mul, transpose_one, Matrix.mul_one, map_add]

theorem squareL_monodromy_twist (χ : W →ₜ* ℂˣ) :
    deligneMonodromy (squareL δ (twistL χ φ)) = deligneMonodromy (squareL δ φ) := by
  rw [squareL_twist, deligneMonodromy_twistL]

/-- Dimension of the alternating tensor space, including the zero cases. -/
theorem alternating_rank (m : ℕ) :
    Module.finrank ℂ (square (Fin m) (-1)) = m * (m-1) / 2 := by
  let j : square (Fin m) (-1) →ₗ[ℂ] (Strict m → ℂ) :=
    { toFun := fun Z p => Z.val p.val.1 p.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro Z h
    have hz (i j : Fin m) : Z.val j i = -Z.val i j := by
      have e : Z.valᵀ = (-1 : ℂ) • Z.val := Z.property
      simpa using congrArg (fun A => A i j) e
    apply Subtype.ext
    ext a b
    rcases lt_trichotomy a b with h'|rfl|h'
    · exact congrFun h ⟨(a,b),h'⟩
    · have v := hz a a
      change Z.val a a = 0
      linear_combination v / 2
    · rw [hz]
      simp [show Z.val b a = 0 from congrFun h ⟨(b,a),h'⟩]
  have sj : Function.Surjective j := by
    intro v
    let P : Sq (Fin m) := Matrix.of fun a b => if h : a < b then v ⟨(a,b),h⟩ else 0
    refine ⟨⟨P-Pᵀ, ?_⟩, ?_⟩
    · change (P-Pᵀ)ᵀ = (-1 : ℂ) • (P-Pᵀ)
      simp
    · funext ⟨⟨a,b⟩,h⟩
      change a < b at h
      change P a b - P b a = v ⟨(a,b),h⟩
      simp [P,h,h.not_gt]
  rw [(LinearEquiv.ofBijective j ⟨hj,sj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card, card_strict]

/-- Dimension of the symmetric tensor space. -/
theorem symmetric_rank (m : ℕ) :
    Module.finrank ℂ (square (Fin m) 1) = m * (m+1) / 2 := by
  let j : (Sym2 (Fin m) → ℂ) →ₗ[ℂ] square (Fin m) 1 :=
    { toFun := fun v => ⟨Matrix.of fun a b => v s(a,b), by
        change (Matrix.of fun a b => v s(a,b))ᵀ = (1 : ℂ) • _
        rw [one_smul]
        ext a b
        exact congrArg v Sym2.eq_swap⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hj : Function.Injective j := by
    intro v w h
    funext p
    induction p using Sym2.inductionOn with
    | _ a b => exact congrArg (fun A => A.val a b) h
  have sj : Function.Surjective j := by
    intro Z
    have e : Z.valᵀ = (1 : ℂ) • Z.val := Z.property
    rw [one_smul] at e
    refine ⟨Sym2.lift ⟨fun a b => Z.val a b, fun a b => ?_⟩, rfl⟩
    exact congrArg (fun A => A b a) e
  rw [← (LinearEquiv.ofBijective j ⟨hj,sj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

end Langlands.Endoscopy.ClassicalReflection
