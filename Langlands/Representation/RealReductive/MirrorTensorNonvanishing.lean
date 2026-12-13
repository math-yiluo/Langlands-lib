import Langlands.Algebra.HarishChandra.VermaChamberIdeal
import Langlands.Algebra.HarishChandra.MirrorVermaCharacter
import Langlands.Representation.RealReductive.TensorAnnihilatorTransfer
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Nonvanishing of tensor coordinates on a translated block -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.MirrorTensor

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra Langlands.Archimedean
open scoped TensorProduct

variable {L V F : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- Contraction in the second factor. -/
def slice (l : Module.Dual ℂ F) : V ⊗[ℂ] F →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V)

@[simp] theorem slice_tmul (l : Module.Dual ℂ F) (v : V) (f : F) :
    slice l (v ⊗ₜ[ℂ] f) = l f • v := rfl

variable (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (D : L →ₗ⁅ℂ⁆ Module.End ℂ F)

theorem slice_lie (l : Module.Dual ℂ F) (x : L) (y : V ⊗[ℂ] F) :
    slice l (tensorLieAction d D x y) = d x (slice l y) + slice (l.comp (D x)) y := by
  induction y using TensorProduct.inductionOn with
  | tmul v f => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel

private theorem slice_vanish (S : Submodule ℂ (V ⊗[ℂ] F))
    (hS : ∀ x, ∀ y ∈ S, tensorLieAction d D x y ∈ S) (q : Module.Dual ℂ V)
    (h : ∀ l : Module.Dual ℂ F, ∀ y ∈ S, q (slice l y) = 0) (a : U) :
    ∀ l : Module.Dual ℂ F, ∀ y ∈ S, q (lift ℂ d a (slice l y)) = 0 := by
  induction a using InfinitesimalCharacter.envInduction generalizing q with
  | algebraMap c =>
    intro l y hy
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, h l y hy, smul_zero]
  | ι x =>
    intro l y hy
    have he := h l _ (hS x y hy)
    rwa [slice_lie, map_add, h _ y hy, add_zero, ← lift_ι_apply] at he
  | add a b ha hb =>
    intro l y hy
    rw [map_add, LinearMap.add_apply, map_add, ha q h l y hy, hb q h l y hy, add_zero]
  | mul a b ha hb =>
    intro l y hy
    rw [map_mul, Module.End.mul_apply]
    exact hb (q.comp (lift ℂ d a)) (ha q h) l y hy

/-- The largest two-sided ideal on whose images `q` vanishes. -/
def ideal (q : Module.Dual ℂ V) : Submodule ℂ U where
  carrier := {a | ∀ (b : U) (v : V), q (lift ℂ d b (lift ℂ d a v)) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb c v
    rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb, add_zero]
  smul_mem' := by
    intro c a ha b v
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, ha, smul_zero]

private def leftAction : L →ₗ⁅ℂ⁆ Module.End ℂ U :=
  (Algebra.lmul ℂ U).toLieHom.comp (ι ℂ)

private theorem eval_slice (a : U) (v : V) (f : F) (l : Module.Dual ℂ F) :
    lift ℂ d (slice l (lift ℂ (tensorLieAction leftAction D) a (1 ⊗ₜ[ℂ] f))) v =
      slice l (lift ℂ (tensorLieAction d D) a (v ⊗ₜ[ℂ] f)) := by
  let E := (LinearMap.applyₗ (R := ℂ) v).comp (lift ℂ d).toLinearMap
  let T := E.rTensor F
  have ht (x : L) : T.comp (tensorLieAction leftAction D x) = (tensorLieAction d D x).comp T := by
    apply TensorProduct.ext'
    intro b y
    have hE : E (leftAction x b) = d x (E b) := by
      change lift ℂ d (ι ℂ x * b) v = d x (lift ℂ d b v)
      rw [map_mul, Module.End.mul_apply, lift_ι_apply]
    simp [T, hE]
  have he := lift_apply_map_of_intertwines (tensorLieAction leftAction D) (tensorLieAction d D)
    T (fun x t => LinearMap.congr_fun (ht x) t) a (1 ⊗ₜ[ℂ] f)
  have h1 : T (1 ⊗ₜ[ℂ] f) = v ⊗ₜ[ℂ] f := by simp [T, E]
  rw [h1] at he
  rw [← he]
  suffices ∀ t : U ⊗[ℂ] F, E (slice l t) = slice l (T t) from this _
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul b y => simp [T]
  | add t u ht hu => rw [map_add, map_add, map_add, map_add, ht, hu]

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {X Y : H}

private theorem exists_mirror (B : WeightBasis H) (hC : IsSplitCartan H)
    (hX : IsRealRegular H X) (hY : IsRealRegular H Y)
    (Λ : H →ₗ[ℂ] ℂ) (hΛ : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re)
    (q : Module.Dual ℂ V) (hne : q ≠ 0)
    (hp : ∀ x ∈ positiveRootSubmodule H X, ∀ v, q (d x v) = 0)
    (hc : ∀ h : H, ∀ v, q (d h v) = (Λ + B.rho X) h * q v) :
    ∃ r : Module.Dual ℂ U, r 1 = 1 ∧ ideal d q ⊔ vermaIdeal H Y (Λ + B.rho Y) ≤ r.ker := by
  have hl : ∀ a ∈ ideal d q, ∀ b : U, b*a ∈ ideal d q := by
    intro a ha b c v
    rw [map_mul, Module.End.mul_apply, ← Module.End.mul_apply (lift ℂ d c), ← map_mul]
    exact ha _ _
  have hr : ∀ a ∈ ideal d q, ∀ b : U, a*b ∈ ideal d q := by
    intro a ha b c v
    rw [map_mul, Module.End.mul_apply]
    exact ha _ _
  have h1 : 1 ∉ ideal d q ⊔ vermaIdeal H X (Λ + B.rho X) := by
    intro h
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h
    apply hne
    ext v
    have hz := mirrorVerma_vanish (Λ + B.rho X) (lift ℂ d) q (X := X)
      (by simpa only [lift_ι_apply] using hp) (by simpa only [lift_ι_apply] using hc) hb v
    have ha' := ha 1 v
    rw [map_one, Module.End.one_apply] at ha'
    have he' := congrArg (fun u => q (lift ℂ d u v)) he
    change q v = 0
    simpa only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply, ha', hz, add_zero]
      using he'.symm
  let K := ideal d q ⊔ vermaIdeal H Y (Λ + B.rho Y)
  have h1' : K.mkQ 1 ≠ 0 := mt (Submodule.Quotient.mk_eq_zero K).mp
    (B.proper_antidominant hC hX hY Λ hΛ _ hl hr h1)
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one ℂ h1'
  refine ⟨r.comp K.mkQ, hr, fun x hx => LinearMap.mem_ker.mpr ?_⟩
  change r (K.mkQ x) = 0
  rw [show K.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hx, map_zero]

/-- Suppose a stable subspace contains the image of a central element whose
value at the desired translated parameter is nonzero. A coordinate of the
original functional is then nonzero on this subspace. -/
theorem exists_slice (B : WeightBasis H) (hC : IsSplitCartan H)
    (hX : IsRealRegular H X) (hY : IsRealRegular H Y)
    (Λ μ : H →ₗ[ℂ] ℂ) (hΛ : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re)
    (q : Module.Dual ℂ V) (hne : q ≠ 0)
    (hp : ∀ x ∈ positiveRootSubmodule H X, ∀ v, q (d x v) = 0)
    (hc : ∀ h : H, ∀ v, q (d h v) = (Λ + B.rho X) h * q v)
    (l : Module.Dual ℂ F) (hl : l ≠ 0)
    (hlp : ∀ x ∈ positiveRootSubmodule H Y, ∀ f, l (D x f) = 0)
    (hlc : ∀ h : H, ∀ f, l (D h f) = μ h * l f)
    (S : Submodule ℂ (V ⊗[ℂ] F)) (hS : ∀ x, ∀ y ∈ S, tensorLieAction d D x y ∈ S)
    (z : Z) (hz : highestWeightParameterCharacter hC (Λ + μ) z ≠ 0)
    (himg : ∀ y, lift ℂ (tensorLieAction d D) z.val y ∈ S) :
    ∃ l' : Module.Dual ℂ F, ∃ y ∈ S, q (slice l' y) ≠ 0 := by
  by_contra! h
  obtain ⟨r, hr, hk⟩ := exists_mirror d B hC hX hY Λ hΛ q hne hp hc
  have hv : vermaIdeal H Y (Λ + B.rho Y) ≤ r.ker := le_sup_right.trans hk
  let Q : Module.Dual ℂ (U ⊗[ℂ] F) := r.comp (slice l)
  have hpos : ∀ x ∈ positiveRootSubmodule H Y, ∀ t,
      Q (lift ℂ (tensorLieAction leftAction D) (ι ℂ x) t) = 0 := by
    intro x hx t
    rw [lift_ι_apply, show Q = r.comp (slice l) from rfl, LinearMap.comp_apply, slice_lie, map_add]
    have he : l.comp (D x) = 0 := LinearMap.ext (hlp x hx)
    have hs : slice (V := U) (l.comp (D x)) t = 0 := by simp [he, slice]
    rw [hs, map_zero, add_zero]
    exact LinearMap.mem_ker.mp (hv (positive_mul_mem_vermaIdeal _ _ hx _))
  have hcart : ∀ h : H, ∀ t, Q (lift ℂ (tensorLieAction leftAction D) (ι ℂ (h : L)) t) =
      (Λ + μ + B.rho Y) h * Q t := by
    intro a t
    rw [lift_ι_apply]
    induction t using TensorProduct.inductionOn with
    | tmul b f =>
      have he := LinearMap.mem_ker.mp (hv (cartan_mul_mem_vermaIdeal Y (Λ + B.rho Y) a b))
      rw [sub_mul, ← Algebra.smul_def, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
      simp only [Q, tensorLieAction_tmul, map_add, LinearMap.comp_apply, slice_tmul, map_smul,
        smul_eq_mul, hlc, show leftAction (a : L) b = ι ℂ (a : L) * b from rfl, he,
        LinearMap.add_apply]
      ring
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
  obtain ⟨f, hf⟩ := Function.ne_iff.mp (show ⇑l ≠ ⇑(0 : Module.Dual ℂ F) from
    fun he => hl (LinearMap.ext (congrFun he)))
  let t := lift ℂ (tensorLieAction leftAction D) z.val (1 ⊗ₜ[ℂ] f)
  have ht : slice l t ∈ ideal d q := by
    intro a v
    dsimp only [t]
    rw [eval_slice]
    exact slice_vanish d D S hS q h a l _ (himg _)
  have he : Q t = 0 := LinearMap.mem_ker.mp (hk (Submodule.mem_sup_left ht))
  have he' := transpose_eigen_center hC hY B _ _ Q hpos hcart z (1 ⊗ₜ[ℂ] f)
  rw [add_sub_cancel_right, show Q _ = 0 from he] at he'
  simp only [Q, LinearMap.comp_apply, slice_tmul, map_smul, smul_eq_mul, hr, mul_one] at he'
  exact mul_ne_zero hz hf he'.symm

end Langlands.RealReductive.MirrorTensor
