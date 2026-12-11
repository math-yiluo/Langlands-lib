import Langlands.Algebra.CliffordWignerIdentity
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

/-!
# Exterior multiplication and contraction on `Λ L^*`

For a complex vector space `L`, this file defines on the exterior algebra `Λ L^*` of the dual
space the exterior multiplication `ε(φ) ω = φ ∧ ω` (`φ ∈ L^*`) and the contraction `ι(x)`
(`x ∈ L`, the left contraction by the evaluation at `x`), and proves:

* the canonical anticommutation relations `IsCAR`;
* naturality: the algebra automorphism `Λ(B^{-*})` of `Λ L^*` induced by `φ ↦ φ ∘ B⁻¹` for a
  linear automorphism `B` of `L` satisfies `Λ(B^{-*}) ε(φ) = ε(φ ∘ B⁻¹) Λ(B^{-*})` and
  `Λ(B^{-*}) ι(x) = ι(B x) Λ(B^{-*})`;
* the grade involution `γ` (`-1` on `L^*`) anticommutes with `ε(φ)` and `ι(x)` and commutes
  with every `Λ(f)`;
* for the endomorphism `Λ(h^*)` induced by the transpose of a linear map `h` of `L`:
  `Λ(h₁^*) Λ(h₂^*) = Λ((h₂ h₁)^*)`, `Λ(h^*) ε(φ) = ε(φ ∘ h) Λ(h^*)`,
  `Λ(h^*) ι(h y) = ι(y) Λ(h^*)`, and `ι(x) ε(φ) = Λ(h^*)` for `h y = y - φ(y) x` when
  `φ(x) = 1`;
* for a Lie algebra `𝔤` with a basis `(e_j)`: the product `∏_{z ∈ zs} ι(e_z) ε(eᶻ)` is `Λ(Q^*)`
  for the projection `Q` killing the `e_z`, `z ∈ zs`, and fixing the other `e_j`; the operator
  `λ(x)` of `Langlands.CliffordWigner.lam` is the derivation of `Λ 𝔤^*` extending
  `φ ↦ -φ ∘ ad x`, and it commutes with `Λ(h^*)` when `h` commutes with `ad x`.

See `DualExteriorCAR.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.CliffordWigner

universe uL

variable (L : Type uL) [AddCommGroup L] [Module ℂ L]

/-- The exterior algebra `Λ L^*` of the dual space. -/
abbrev DualExterior : Type uL := ExteriorAlgebra ℂ (Module.Dual ℂ L)

/-- Left exterior multiplication `ε(φ) ω = φ ∧ ω` on `Λ L^*`. -/
def extMul : Module.Dual ℂ L →ₗ[ℂ] Module.End ℂ (DualExterior L) :=
  LinearMap.mul ℂ (DualExterior L) ∘ₗ ExteriorAlgebra.ι ℂ

/-- The contraction `ι(x)` on `Λ L^*`: the left contraction by the evaluation at `x`. -/
def contr : L →ₗ[ℂ] Module.End ℂ (DualExterior L) :=
  CliffordAlgebra.contractLeft ∘ₗ Module.Dual.eval ℂ L

/-- The grade involution of `Λ L^*`, equal to `(-1)^q` on `Λ^q L^*`. -/
def gradeInv : Module.End ℂ (DualExterior L) :=
  (CliffordAlgebra.involute : DualExterior L →ₐ[ℂ] DualExterior L).toLinearMap

variable {L}

theorem extMul_apply (φ : Module.Dual ℂ L) (ω : DualExterior L) :
    extMul L φ ω = ExteriorAlgebra.ι ℂ φ * ω := rfl

theorem contr_apply (x : L) (ω : DualExterior L) :
    contr L x ω = CliffordAlgebra.contractLeft (Module.Dual.eval ℂ L x) ω := rfl

theorem gradeInv_apply (ω : DualExterior L) : gradeInv L ω = CliffordAlgebra.involute ω := rfl

/-- `ι(x)` vanishes on the scalars. -/
theorem contr_algebraMap (x : L) (r : ℂ) : contr L x (algebraMap ℂ (DualExterior L) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ _ r

/-- `ι(x)(φ ∧ ω) = φ(x) ω - φ ∧ ι(x) ω`. -/
theorem contr_ι_mul (x : L) (φ : Module.Dual ℂ L) (ω : DualExterior L) :
    contr L x (ExteriorAlgebra.ι ℂ φ * ω) =
      φ x • ω - ExteriorAlgebra.ι ℂ φ * contr L x ω :=
  CliffordAlgebra.contractLeft_ι_mul _ φ ω

/-- Exterior multiplication and contraction satisfy the canonical anticommutation
relations. -/
theorem isCAR_extMul_contr : IsCAR (extMul L) (contr L) where
  ext_anticomm φ ψ := by
    refine LinearMap.ext fun ω => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, extMul_apply, LinearMap.zero_apply,
      ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
  con_anticomm x y := by
    refine LinearMap.ext fun ω => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, contr_apply, LinearMap.zero_apply]
    rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]
  ext_con φ x := by
    refine LinearMap.ext fun ω => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, extMul_apply, Module.algebraMap_end_apply]
    rw [contr_ι_mul]
    abel

/-- The automorphism `Λ(B^{-*})` of `Λ L^*` induced by `φ ↦ φ ∘ B⁻¹`. -/
def dualExteriorMap (B : L ≃ₗ[ℂ] L) : Module.End ℂ (DualExterior L) :=
  (ExteriorAlgebra.map (B.symm : L →ₗ[ℂ] L).dualMap).toLinearMap

theorem dualExteriorMap_apply (B : L ≃ₗ[ℂ] L) (ω : DualExterior L) :
    dualExteriorMap B ω = ExteriorAlgebra.map (B.symm : L →ₗ[ℂ] L).dualMap ω := rfl

theorem dualExteriorMap_ι_mul (B : L ≃ₗ[ℂ] L) (φ : Module.Dual ℂ L) (ω : DualExterior L) :
    dualExteriorMap B (ExteriorAlgebra.ι ℂ φ * ω) =
      ExteriorAlgebra.ι ℂ (φ ∘ₗ (B.symm : L →ₗ[ℂ] L)) * dualExteriorMap B ω := by
  rw [dualExteriorMap_apply, map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.dualMap_apply',
    dualExteriorMap_apply]

theorem dualExteriorMap_mul_extMul (B : L ≃ₗ[ℂ] L) (φ : Module.Dual ℂ L) :
    dualExteriorMap B * extMul L φ =
      extMul L (φ ∘ₗ (B.symm : L →ₗ[ℂ] L)) * dualExteriorMap B := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, extMul_apply, dualExteriorMap_ι_mul]

theorem dualExteriorMap_mul_contr (B : L ≃ₗ[ℂ] L) (x : L) :
    dualExteriorMap B * contr L x = contr L (B x) * dualExteriorMap B := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply]
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contr_algebraMap, map_zero, dualExteriorMap_apply, AlgHom.commutes, contr_algebraMap]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | ι_mul ω φ h =>
    change dualExteriorMap B (contr L x (ExteriorAlgebra.ι ℂ φ * ω)) =
      contr L (B x) (dualExteriorMap B (ExteriorAlgebra.ι ℂ φ * ω))
    rw [contr_ι_mul, map_sub, map_smul, dualExteriorMap_ι_mul, dualExteriorMap_ι_mul, contr_ι_mul,
      h]
    simp

theorem gradeInv_ι_mul (φ : Module.Dual ℂ L) (ω : DualExterior L) :
    gradeInv L (ExteriorAlgebra.ι ℂ φ * ω) = -(ExteriorAlgebra.ι ℂ φ * gradeInv L ω) := by
  rw [gradeInv_apply, map_mul, gradeInv_apply,
    show (CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ φ) : DualExterior L) =
      -ExteriorAlgebra.ι ℂ φ from CliffordAlgebra.involute_ι φ, neg_mul]

theorem gradeInv_mul_extMul (φ : Module.Dual ℂ L) :
    gradeInv L * extMul L φ = -(extMul L φ * gradeInv L) := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, extMul_apply, LinearMap.neg_apply, gradeInv_ι_mul]

theorem gradeInv_mul_contr (x : L) : gradeInv L * contr L x = -(contr L x * gradeInv L) := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply]
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contr_algebraMap, map_zero, gradeInv_apply, AlgHom.commutes, contr_algebraMap, neg_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]
  | ι_mul ω φ h =>
    change gradeInv L (contr L x (ExteriorAlgebra.ι ℂ φ * ω)) =
      -contr L x (gradeInv L (ExteriorAlgebra.ι ℂ φ * ω))
    rw [contr_ι_mul, map_sub, map_smul, gradeInv_ι_mul, gradeInv_ι_mul, map_neg, contr_ι_mul, h]
    simp only [mul_neg, neg_neg, neg_sub]

theorem gradeInv_mul_self : gradeInv L * gradeInv L = 1 := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, gradeInv_apply, Module.End.one_apply]
  exact CliffordAlgebra.involute_involutive ω

/-- The grade involution commutes with the automorphism induced by a linear map. -/
theorem gradeInv_mul_map (f : Module.Dual ℂ L →ₗ[ℂ] Module.Dual ℂ L) :
    gradeInv L * (ExteriorAlgebra.map f).toLinearMap =
      (ExteriorAlgebra.map f).toLinearMap * gradeInv L := by
  have h : (CliffordAlgebra.involute : DualExterior L →ₐ[ℂ] DualExterior L).comp
      (ExteriorAlgebra.map f) = (ExteriorAlgebra.map f).comp CliffordAlgebra.involute := by
    refine CliffordAlgebra.hom_ext (LinearMap.ext fun φ => ?_)
    simp [ExteriorAlgebra.map_apply_ι, CliffordAlgebra.involute_ι]
  exact congrArg AlgHom.toLinearMap h

/-- The grade involution is the automorphism induced by `-1`. -/
theorem gradeInv_eq_map :
    gradeInv L = (ExteriorAlgebra.map (-LinearMap.id : Module.Dual ℂ L →ₗ[ℂ] _)).toLinearMap := by
  have h : (CliffordAlgebra.involute : DualExterior L →ₐ[ℂ] DualExterior L) =
      ExteriorAlgebra.map (-LinearMap.id : Module.Dual ℂ L →ₗ[ℂ] _) := by
    refine CliffordAlgebra.hom_ext (LinearMap.ext fun φ => ?_)
    simp [CliffordAlgebra.involute_ι]
  exact congrArg AlgHom.toLinearMap h

/-- The endomorphism `Λ(h^*)` of `Λ L^*` induced by the transpose of a linear map `h` of `L`. -/
abbrev transposeMap (h : L →ₗ[ℂ] L) : Module.End ℂ (DualExterior L) :=
  (ExteriorAlgebra.map h.dualMap).toLinearMap

theorem transposeMap_comp (h₁ h₂ : L →ₗ[ℂ] L) :
    transposeMap h₁ * transposeMap h₂ = transposeMap (h₂ ∘ₗ h₁) := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl

theorem transposeMap_mul_extMul (h : L →ₗ[ℂ] L) (φ : Module.Dual ℂ L) :
    transposeMap h * extMul L φ = extMul L (h.dualMap φ) * transposeMap h := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, extMul_apply, AlgHom.toLinearMap_apply, map_mul,
    ExteriorAlgebra.map_apply_ι]

/-- `Λ(h^*) ι(h y) = ι(y) Λ(h^*)`. -/
theorem transposeMap_mul_contr (h : L →ₗ[ℂ] L) (y : L) :
    transposeMap h * contr L (h y) = contr L y * transposeMap h := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply]
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => rw [contr_algebraMap, map_zero, AlgHom.commutes, contr_algebraMap]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | ι_mul ω φ ih =>
    change ExteriorAlgebra.map h.dualMap (contr L (h y) (ExteriorAlgebra.ι ℂ φ * ω)) =
      contr L y (ExteriorAlgebra.map h.dualMap (ExteriorAlgebra.ι ℂ φ * ω))
    rw [contr_ι_mul, map_sub, map_smul, map_mul, map_mul, ExteriorAlgebra.map_apply_ι,
      contr_ι_mul, ih, LinearMap.dualMap_apply]

/-- For `φ(x) = 1`, `ι(x) ε(φ) = Λ(h^*)` with `h y = y - φ(y) x`. -/
theorem contr_mul_extMul_eq_transposeMap (x : L) (φ : Module.Dual ℂ L) (hφ : φ x = 1) :
    contr L x * extMul L φ = transposeMap (LinearMap.id - φ.smulRight x) := by
  set g : Module.Dual ℂ L →ₗ[ℂ] Module.Dual ℂ L := (LinearMap.id - φ.smulRight x).dualMap
    with hg_def
  have hd : ∀ ψ, g ψ = ψ - ψ x • φ := fun ψ => by
    ext y
    simp [g, mul_comm]
  have h1 : ExteriorAlgebra.ι ℂ φ * ExteriorAlgebra.ι ℂ φ = 0 := ExteriorAlgebra.ι_sq_zero φ
  have key : ∀ ω : DualExterior L,
      ω - ExteriorAlgebra.ι ℂ φ * contr L x ω = ExteriorAlgebra.map g ω := by
    intro ω
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap r => rw [contr_algebraMap, mul_zero, sub_zero, AlgHom.commutes]
    | add a b ha hb => rw [map_add, map_add, mul_add, ← ha, ← hb]; abel
    | ι_mul ω ψ ih =>
      change ExteriorAlgebra.ι ℂ ψ * ω - ExteriorAlgebra.ι ℂ φ *
          contr L x (ExteriorAlgebra.ι ℂ ψ * ω) = ExteriorAlgebra.map g (ExteriorAlgebra.ι ℂ ψ * ω)
      rw [contr_ι_mul, map_mul, ExteriorAlgebra.map_apply_ι, hd, ← ih, map_sub, map_smul]
      have h2 : ExteriorAlgebra.ι ℂ ψ * ExteriorAlgebra.ι ℂ φ =
          -(ExteriorAlgebra.ι ℂ φ * ExteriorAlgebra.ι ℂ ψ) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ψ φ)
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h1, h2, smul_zero,
        sub_zero, neg_mul]
      abel
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, extMul_apply, AlgHom.toLinearMap_apply]
  rw [contr_ι_mul, hφ, one_smul]
  exact key ω

section Lie

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : Type*} [Fintype κ]
  (e : Module.Basis κ ℂ 𝔤)

omit [Fintype κ] in
/-- The transpose of `y ↦ y - eᶻ(y) e_z` is the projection along `eᶻ`. -/
theorem contr_mul_extMul_basis (z : κ) :
    contr 𝔤 (e z) * extMul 𝔤 (e.coord z) =
      transposeMap (LinearMap.id - (e.coord z).smulRight (e z)) :=
  contr_mul_extMul_eq_transposeMap _ _ (by simp)

omit [Fintype κ] in
/-- On `Λ 𝔤^*`, `∏_{z ∈ zs} ι(e_z) ε(eᶻ) = Λ(Q^*)` for the projection `Q` of `𝔤` killing the
`e_z`, `z ∈ zs`, and fixing the other basis vectors. -/
theorem basicProj_eq_transposeMap [DecidableEq κ] (zs : List κ) (Q : 𝔤 →ₗ[ℂ] 𝔤)
    (hQ : ∀ j, Q (e j) = if j ∈ zs then 0 else e j) :
    basicProj (extMul 𝔤) (contr 𝔤) e zs = transposeMap Q := by
  induction zs generalizing Q with
  | nil =>
    have : Q = LinearMap.id := e.ext fun j => by simp [hQ]
    subst this
    simp only [basicProj, List.map_nil, List.prod_nil, transposeMap, LinearMap.dualMap_id,
      ExteriorAlgebra.map_id, AlgHom.toLinearMap_id, Module.End.one_eq_id]
  | cons z zs ih =>
    let Q' : 𝔤 →ₗ[ℂ] 𝔤 := e.constr ℂ fun j => if j ∈ zs then 0 else e j
    have hQ' : ∀ j, Q' (e j) = if j ∈ zs then 0 else e j := fun j => e.constr_basis ℂ _ j
    have hcomp : Q' ∘ₗ (LinearMap.id - (e.coord z).smulRight (e z)) = Q := by
      refine e.ext fun j => ?_
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply, hQ]
      by_cases hj : j = z
      · subst hj
        simp
      · simp [hj, hQ']
    simp only [basicProj, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih Q' hQ', contr_mul_extMul_basis, transposeMap_comp, hcomp]

omit [Fintype κ] in
/-- `ι(e_z) ∏_{z' ∈ zs} ι(e_z') ε(eᶻ') = 0` for `z ∈ zs`. -/
theorem contr_mul_basicProj [DecidableEq κ] (zs : List κ) {z : κ} (hz : z ∈ zs) :
    contr 𝔤 (e z) * basicProj (extMul 𝔤) (contr 𝔤) e zs = 0 := by
  rw [basicProj_eq_transposeMap e zs _ fun j => e.constr_basis ℂ _ j, ← transposeMap_mul_contr,
    e.constr_basis]
  simp [hz]

theorem lam_one (x : 𝔤) : lam (extMul 𝔤) (contr 𝔤) e x 1 = 0 := by
  rw [lam_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Module.End.mul_apply, show (1 : DualExterior 𝔤) = algebraMap ℂ (DualExterior 𝔤) 1 from
    (map_one _).symm, contr_algebraMap, map_zero]

/-- `λ(x)` is the derivation of `Λ 𝔤^*` extending the coadjoint action `φ ↦ -φ ∘ ad x`. -/
theorem lam_ι_mul (x : 𝔤) (φ : Module.Dual ℂ 𝔤) (ω : DualExterior 𝔤) :
    lam (extMul 𝔤) (contr 𝔤) e x (ExteriorAlgebra.ι ℂ φ * ω) =
      ExteriorAlgebra.ι ℂ (-(φ ∘ₗ (LieAlgebra.ad ℂ 𝔤 x : Module.End ℂ 𝔤))) * ω +
        ExteriorAlgebra.ι ℂ φ * lam (extMul 𝔤) (contr 𝔤) e x ω := by
  have h := LinearMap.congr_fun (lam_mul_ext_sub e isCAR_extMul_contr x φ) ω
  simp only [LinearMap.sub_apply, Module.End.mul_apply, extMul_apply] at h
  rw [← h]
  abel

/-- `Λ(h^*)` commutes with `λ(x)` when `h` commutes with `ad x`. -/
theorem transposeMap_mul_lam (h : 𝔤 →ₗ[ℂ] 𝔤) (x : 𝔤)
    (hx : h ∘ₗ (LieAlgebra.ad ℂ 𝔤 x : Module.End ℂ 𝔤) =
      (LieAlgebra.ad ℂ 𝔤 x : Module.End ℂ 𝔤) ∘ₗ h) :
    transposeMap h * lam (extMul 𝔤) (contr 𝔤) e x =
      lam (extMul 𝔤) (contr 𝔤) e x * transposeMap h := by
  refine LinearMap.ext fun ω => ?_
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply]
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, lam_one, smul_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | ι_mul ω φ ih =>
    change ExteriorAlgebra.map h.dualMap (lam (extMul 𝔤) (contr 𝔤) e x
        (ExteriorAlgebra.ι ℂ φ * ω)) =
      lam (extMul 𝔤) (contr 𝔤) e x (ExteriorAlgebra.map h.dualMap (ExteriorAlgebra.ι ℂ φ * ω))
    rw [lam_ι_mul, map_add, map_mul, map_mul, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, ih, map_mul, ExteriorAlgebra.map_apply_ι, lam_ι_mul]
    congr 3
    ext y
    simp only [LinearMap.dualMap_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply h, hx, LinearMap.comp_apply]

end Lie

end Langlands.CliffordWigner
