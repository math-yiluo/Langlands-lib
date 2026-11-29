import Langlands.AlgebraicGeometry.AffineCechDeRhamH2
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroPullback
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # Cup product of total degree-one cochains -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

namespace RelativeForms

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private lemma dZero_mul (a b : A) : dZero R A (a * b) = a • dZero R A b + b • dZero R A a :=
  (KaehlerDifferential.D R A).leibniz a b

end RelativeForms

open RelativeForms

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X)

private abbrev edge01 : Fin 2 → Fin 3 := (2 : Fin 3).succAbove
private abbrev edge02 : Fin 2 → Fin 3 := (1 : Fin 3).succAbove
private abbrev edge12 : Fin 2 → Fin 3 := (0 : Fin 3).succAbove

private abbrev rFun {p q : ℕ} (a : Cochains U (functions f) p)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) : tupleSections f U σ :=
  restrictCochain (functions f) a σ θ

private abbrev rOne {p q : ℕ} (a : Cochains U (oneForms f) p)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) : Ω[(tupleSections f U σ)⁄R] :=
  restrictCochain (oneForms f) a σ θ

private abbrev funValue {p : ℕ} (a : Cochains U (functions f) p) (σ : Fin (p + 1) → U.I₀) :
    tupleSections f U σ := a σ

private abbrev oneValue {p : ℕ} (a : Cochains U (oneForms f) p) (σ : Fin (p + 1) → U.I₀) :
    Ω[(tupleSections f U σ)⁄R] := a σ

private lemma funValue_cechD_zero (h : C0 f U) (σ : Fin 2 → U.I₀) :
    funValue f U (cechD U (functions f) 0 h) σ =
      rFun f U h σ (vertex 1) - rFun f U h σ (vertex 0) :=
  cechD_zero_apply (functions f) h σ

private lemma funValue_cechD_one (h : Cochains U (functions f) 1) (σ : Fin 3 → U.I₀) :
    funValue f U (cechD U (functions f) 1 h) σ =
      rFun f U h σ edge12 - rFun f U h σ edge02 + rFun f U h σ edge01 :=
  cechD_one_apply (functions f) h σ

private lemma oneValue_cechD_zero (h : Cochains U (oneForms f) 0) (σ : Fin 2 → U.I₀) :
    oneValue f U (cechD U (oneForms f) 0 h) σ =
      rOne f U h σ (vertex 1) - rOne f U h σ (vertex 0) :=
  cechD_zero_apply (oneForms f) h σ

/-- Alexander–Whitney multiplication in total degrees one and one with the
sign `(-1)^(form degree of the first factor × Čech degree of the second factor)`. -/
def cupOneCochain (a b : C1 f U) : C2 f U :=
  (fun σ => rFun f U a.1 σ edge01 * rFun f U b.1 σ edge12,
   fun σ => funValue f U a.1 σ • rOne f U b.2 σ (vertex 1) - funValue f U b.1 σ • rOne f U a.2 σ (vertex 0),
   fun σ => wedge (a.2 σ) (b.2 σ))

private def cupZeroOne (h : C0 f U) (b : C1 f U) : C1 f U :=
  (fun σ => rFun f U h σ (vertex 0) * funValue f U b.1 σ, fun σ => funValue f U h σ • oneValue f U b.2 σ)

private def cupOneZero (a : C1 f U) (k : C0 f U) : C1 f U :=
  (fun σ => funValue f U a.1 σ * rFun f U k σ (vertex 1), fun σ => funValue f U k σ • oneValue f U a.2 σ)

private lemma rFun_restrict {p q r : ℕ} (a : Cochains U (functions f) p)
    (σ : Fin (r + 1) → U.I₀) (θ : Fin (q + 1) → Fin (r + 1)) (ψ : Fin (p + 1) → Fin (q + 1)) :
    restrictSections f U σ θ (rFun f U a (σ ∘ θ) ψ) = rFun f U a σ (θ ∘ ψ) :=
  restrictCochain_restrict _ a σ θ ψ

private lemma rOne_smul (h : C0 f U) (a : Cochains U (oneForms f) 0)
    (σ : Fin 2 → U.I₀) (i : Fin 2) :
    rOne f U (fun τ => funValue f U h τ • oneValue f U a τ) σ (vertex i) =
      rFun f U h σ (vertex i) • rOne f U a σ (vertex i) :=
  (mapOne (restrictSections f U σ (vertex i))).map_smulₛₗ _ _

private lemma rOne_dZero (h : C0 f U) (σ : Fin 2 → U.I₀) (i : Fin 2) :
    rOne f U (cochainMap U (exteriorD0 f) 0 h) σ (vertex i) =
      dZero R _ (rFun f U h σ (vertex i)) :=
  mapOne_d (restrictSections f U σ (vertex i)) _

private lemma rFun_cechD_zero (h : C0 f U) (σ : Fin 3 → U.I₀) (θ : Fin 2 → Fin 3) :
    rFun f U (cechD U (functions f) 0 h) σ θ =
      rFun f U h σ (vertex (θ 1)) - rFun f U h σ (vertex (θ 0)) := by
  change restrictSections f U σ θ (cechD U (functions f) 0 h (σ ∘ θ)) = _
  rw [cechD_zero_apply, map_sub, rFun_restrict, rFun_restrict]
  rfl

private lemma dOne_closed_chart (b : cocycles f U) (σ : Fin 1 → U.I₀) :
    dOne R _ (oneValue f U b.val.2 σ) = 0 :=
  congrFun (congrArg (fun z : C2 f U => z.2.2) b.property) σ

private lemma cechD_function_cocycle (b : cocycles f U) (σ : Fin 3 → U.I₀) :
    rFun f U b.val.1 σ edge12 - rFun f U b.val.1 σ edge02 + rFun f U b.val.1 σ edge01 = 0 := by
  have hb := congrFun (congrArg (fun z : C2 f U => z.1) b.property) σ
  change cechD U (functions f) 1 b.val.1 σ = 0 at hb
  rwa [cechD_one_apply] at hb

private lemma cechD_form_cocycle (b : cocycles f U) (σ : Fin 2 → U.I₀) :
    rOne f U b.val.2 σ (vertex 1) - rOne f U b.val.2 σ (vertex 0) = dZero R _ (funValue f U b.val.1 σ) := by
  have hb := congrFun (congrArg (fun z : C2 f U => z.2.1) b.property) σ
  change oneValue f U (cechD U (oneForms f) 0 b.val.2) σ - dZero R _ (funValue f U b.val.1 σ) = 0 at hb
  rw [oneValue_cechD_zero, sub_eq_zero] at hb
  exact hb

/-- The total cup of a boundary on the left and a cocycle on the right is
an actual total boundary, with explicit primitive. -/
lemma cupOneCochain_D0_left (h : C0 f U) (b : cocycles f U) :
    cupOneCochain f U (D0 f U h) b.val = D1 f U (cupZeroOne f U h b.val) := by
  apply Prod.ext
  · funext σ
    change rFun f U (cechD U (functions f) 0 h) σ edge01 * rFun f U b.val.1 σ edge12 =
      cechD U (functions f) 1 (cupZeroOne f U h b.val).1 σ
    rw [rFun_cechD_zero, cechD_one_apply]
    change (rFun f U h σ (vertex 1) - rFun f U h σ (vertex 0)) * rFun f U b.val.1 σ edge12 =
      restrictSections f U σ edge12 (rFun f U h (σ ∘ edge12) (vertex 0) * funValue f U b.val.1 (σ ∘ edge12)) -
        restrictSections f U σ edge02 (rFun f U h (σ ∘ edge02) (vertex 0) * funValue f U b.val.1 (σ ∘ edge02)) +
        restrictSections f U σ edge01 (rFun f U h (σ ∘ edge01) (vertex 0) * funValue f U b.val.1 (σ ∘ edge01))
    simp only [map_mul, rFun_restrict]
    have hb := cechD_function_cocycle f U b σ
    change rFun f U b.val.1 σ edge12 - rFun f U b.val.1 σ edge02 + rFun f U b.val.1 σ edge01 = 0 at hb
    have he : rFun f U b.val.1 σ edge02 = rFun f U b.val.1 σ edge12 + rFun f U b.val.1 σ edge01 := by
      linear_combination -hb
    change _ = rFun f U h σ (vertex 1) * rFun f U b.val.1 σ edge12 -
        rFun f U h σ (vertex 0) * rFun f U b.val.1 σ edge02 +
        rFun f U h σ (vertex 0) * rFun f U b.val.1 σ edge01
    rw [he]
    ring
  · apply Prod.ext
    · funext σ
      change funValue f U (cechD U (functions f) 0 h) σ • rOne f U b.val.2 σ (vertex 1) -
          funValue f U b.val.1 σ • rOne f U (cochainMap U (exteriorD0 f) 0 h) σ (vertex 0) =
        oneValue f U (cechD U (oneForms f) 0 (fun τ => funValue f U h τ • oneValue f U b.val.2 τ)) σ -
          dZero R _ (rFun f U h σ (vertex 0) * funValue f U b.val.1 σ)
      rw [funValue_cechD_zero, oneValue_cechD_zero, rOne_smul, rOne_smul, rOne_dZero,
        dZero_mul,
        ← cechD_form_cocycle f U b σ, sub_smul, smul_sub]
      abel
    · funext σ
      change wedge (dZero R _ (funValue f U h σ)) (oneValue f U b.val.2 σ) = dOne R _ (funValue f U h σ • oneValue f U b.val.2 σ)
      rw [dOne_smul, dOne_closed_chart, smul_zero, add_zero] <;> rfl

/-- The total cup of a cocycle on the left and a boundary on the right is
an actual total boundary, with the negative of the right primitive. -/
lemma cupOneCochain_D0_right (a : cocycles f U) (k : C0 f U) :
    cupOneCochain f U a.val (D0 f U k) = -D1 f U (cupOneZero f U a.val k) := by
  apply Prod.ext
  · funext σ
    change rFun f U a.val.1 σ edge01 * rFun f U (cechD U (functions f) 0 k) σ edge12 =
      -(funValue f U (cechD U (functions f) 1 (cupOneZero f U a.val k).1) σ)
    rw [rFun_cechD_zero, funValue_cechD_one]
    change rFun f U a.val.1 σ edge01 * (rFun f U k σ (vertex 2) - rFun f U k σ (vertex 1)) =
      -(restrictSections f U σ edge12 (funValue f U a.val.1 (σ ∘ edge12) * rFun f U k (σ ∘ edge12) (vertex 1)) -
        restrictSections f U σ edge02 (funValue f U a.val.1 (σ ∘ edge02) * rFun f U k (σ ∘ edge02) (vertex 1)) +
        restrictSections f U σ edge01 (funValue f U a.val.1 (σ ∘ edge01) * rFun f U k (σ ∘ edge01) (vertex 1)))
    simp only [map_mul, rFun_restrict]
    have hb := cechD_function_cocycle f U a σ
    have he : rFun f U a.val.1 σ edge02 = rFun f U a.val.1 σ edge12 + rFun f U a.val.1 σ edge01 := by
      linear_combination -hb
    change _ = -(rFun f U a.val.1 σ edge12 * rFun f U k σ (vertex 2) -
        rFun f U a.val.1 σ edge02 * rFun f U k σ (vertex 2) +
        rFun f U a.val.1 σ edge01 * rFun f U k σ (vertex 1))
    rw [he]
    ring
  · apply Prod.ext
    · funext σ
      change funValue f U a.val.1 σ • rOne f U (cochainMap U (exteriorD0 f) 0 k) σ (vertex 1) -
          funValue f U (cechD U (functions f) 0 k) σ • rOne f U a.val.2 σ (vertex 0) =
        -(oneValue f U (cechD U (oneForms f) 0 (fun τ => funValue f U k τ • oneValue f U a.val.2 τ)) σ -
           dZero R _ (funValue f U a.val.1 σ * rFun f U k σ (vertex 1)))
      rw [funValue_cechD_zero, oneValue_cechD_zero, rOne_smul, rOne_smul, rOne_dZero,
        dZero_mul,
        ← cechD_form_cocycle f U a σ, sub_smul, smul_sub]
      abel
    · funext σ
      change wedge (oneValue f U a.val.2 σ) (dZero R _ (funValue f U k σ)) =
        -dOne R _ (funValue f U k σ • oneValue f U a.val.2 σ)
      rw [dOne_smul, dOne_closed_chart, smul_zero, add_zero, wedge_swap] <;> rfl


private lemma rFun_add {p q : ℕ} (a b : Cochains U (functions f) p)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    rFun f U (a + b) σ θ = rFun f U a σ θ + rFun f U b σ θ :=
  map_add (restrictSections f U σ θ) _ _

private lemma rOne_add {p q : ℕ} (a b : Cochains U (oneForms f) p)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    rOne f U (a + b) σ θ = rOne f U a σ θ + rOne f U b σ θ :=
  map_add (mapOne (restrictSections f U σ θ)) _ _

private lemma rFun_smul_base {p q : ℕ} (a : Cochains U (functions f) p) (r : R)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    rFun f U (r • a) σ θ = r • rFun f U a σ θ :=
  (restrictSections f U σ θ).toLinearMap.map_smul r _

private lemma rOne_smul_base {p q : ℕ} (a : Cochains U (oneForms f) p) (r : R)
    (σ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) :
    rOne f U (r • a) σ θ = r • rOne f U a σ θ :=
  ((oneForms f).map (homOfLE (inter_le_comp σ θ)).op).hom.map_smul r _

private lemma wedge_smul_base_left {A : Type u} [CommRing A] [Algebra R A] (r : R) (x y : Ω[A⁄R]) :
    wedge (r • x) y = r • wedge x y := by
  rw [← IsScalarTower.algebraMap_smul A r, wedge_smul_left, IsScalarTower.algebraMap_smul]

private lemma wedge_smul_base_right {A : Type u} [CommRing A] [Algebra R A] (r : R) (x y : Ω[A⁄R]) :
    wedge x (r • y) = r • wedge x y := by
  rw [← IsScalarTower.algebraMap_smul A r, wedge_smul_right, IsScalarTower.algebraMap_smul]

/-- The degree-one cup product is linear separately in both cochains. -/
def cupOneCochainLinear : C1 f U →ₗ[R] C1 f U →ₗ[R] C2 f U := by
  refine LinearMap.mk₂ R (cupOneCochain f U) ?_ ?_ ?_ ?_
  · intro a b c
    refine Prod.ext (funext fun σ => ?_) (Prod.ext (funext fun σ => ?_) (funext fun σ => ?_))
    · simp only [cupOneCochain, Prod.fst_add, Pi.add_apply, rFun_add, add_mul]
    · simp only [cupOneCochain, Prod.fst_add, Prod.snd_add, Pi.add_apply, rOne_add]
      change (funValue f U a.1 σ + funValue f U b.1 σ) • rOne f U c.2 σ (vertex 1) -
          funValue f U c.1 σ • (rOne f U a.2 σ (vertex 0) + rOne f U b.2 σ (vertex 0)) = _
      rw [add_smul, smul_add]
      abel
    · exact wedge_add_left _ _ _
  · intro r a b
    refine Prod.ext (funext fun σ => ?_) (Prod.ext (funext fun σ => ?_) (funext fun σ => ?_))
    · simp only [cupOneCochain, Prod.smul_fst, Pi.smul_apply, rFun_smul_base, smul_mul_assoc]
    · change (r • funValue f U a.1 σ) • rOne f U b.2 σ (vertex 1) -
        funValue f U b.1 σ • rOne f U (r • a.2) σ (vertex 0) =
        r • (funValue f U a.1 σ • rOne f U b.2 σ (vertex 1) -
          funValue f U b.1 σ • rOne f U a.2 σ (vertex 0))
      rw [rOne_smul_base, smul_assoc, smul_comm (funValue f U b.1 σ) r, smul_sub]
    · exact wedge_smul_base_left r _ _
  · intro a b c
    refine Prod.ext (funext fun σ => ?_) (Prod.ext (funext fun σ => ?_) (funext fun σ => ?_))
    · simp only [cupOneCochain, Prod.fst_add, Pi.add_apply, rFun_add, mul_add]
    · simp only [cupOneCochain, Prod.fst_add, Prod.snd_add, Pi.add_apply, rOne_add]
      change funValue f U a.1 σ • (rOne f U b.2 σ (vertex 1) + rOne f U c.2 σ (vertex 1)) -
          (funValue f U b.1 σ + funValue f U c.1 σ) • rOne f U a.2 σ (vertex 0) = _
      rw [smul_add, add_smul]
      abel
    · exact wedge_add_right _ _ _
  · intro r a b
    refine Prod.ext (funext fun σ => ?_) (Prod.ext (funext fun σ => ?_) (funext fun σ => ?_))
    · simp only [cupOneCochain, Prod.smul_fst, Pi.smul_apply, rFun_smul_base, mul_smul_comm]
    · change funValue f U a.1 σ • rOne f U (r • b.2) σ (vertex 1) -
        (r • funValue f U b.1 σ) • rOne f U a.2 σ (vertex 0) =
        r • (funValue f U a.1 σ • rOne f U b.2 σ (vertex 1) -
          funValue f U b.1 σ • rOne f U a.2 σ (vertex 0))
      rw [rOne_smul_base, smul_assoc, smul_comm (funValue f U a.1 σ) r, smul_sub]
    · exact wedge_smul_base_right r _ _

@[simp]
lemma cupOneCochainLinear_apply (a b : C1 f U) : cupOneCochainLinear f U a b = cupOneCochain f U a b := rfl

variable [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- The cup cochain modulo total boundaries depends only on both degree-one classes. -/
def cupH1ToDegreeTwoQuotient : H1 f U →ₗ[R] H1 f U →ₗ[R] (C2 f U ⧸ (D1 f U).range) := by
  let F := ((cupOneCochainLinear f U).compr₂ₛₗ (D1 f U).range.mkQ).compl₁₂
    (cocycles f U).subtype (cocycles f U).subtype
  apply F.liftQ₂ (boundaries f U) (boundaries f U)
  · rintro a ⟨h, rfl⟩
    ext b
    change (D1 f U).range.mkQ (cupOneCochain f U (D0 f U h) b.val) = 0
    rw [cupOneCochain_D0_left, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  · rintro b ⟨k, rfl⟩
    ext a
    change (D1 f U).range.mkQ (cupOneCochain f U a.val (D0 f U k)) = 0
    rw [cupOneCochain_D0_right, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)

@[simp]
lemma cupH1ToDegreeTwoQuotient_class (a b : cocycles f U) :
    cupH1ToDegreeTwoQuotient f U ((boundaries f U).mkQ a) ((boundaries f U).mkQ b) =
      (D1 f U).range.mkQ (cupOneCochain f U a.val b.val) := rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham
