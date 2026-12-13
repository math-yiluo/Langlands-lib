import Langlands.BaseChange.Unitary.SimilitudeDualNumberTensor
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Langlands.Shimura.Unitary.Adelic

/-! # The dual-number kernel in similitude coordinates -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.AlgebraInvolution

variable {k S A : Type*} [CommRing k] [CommRing S] [Algebra k S] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A)

private def infinitesimalUnit {R : Type*} [Ring R] (x : R) : (DualNumber R)ˣ where
  val := (1, x)
  inv := (1, -x)
  val_inv := TrivSqZeroExt.ext (mul_one _) (by
    change 1 * (-x) + x * 1 = 0
    rw [one_mul, mul_one, neg_add_cancel])
  inv_val := TrivSqZeroExt.ext (mul_one _) (by
    change 1 * x + (-x) * 1 = 0
    rw [one_mul, mul_one, add_neg_cancel])

local notation "red" => σ.pointsMap (TrivSqZeroExt.fstHom k S S)
local notation "e" => dualNumberTensor (k := k) (S := S) (A := A)
local notation "τ" => σ.baseChange S
local notation "D" => σ.baseChange (DualNumber S)

private theorem mem_dualKernel_iff (g : σ.Points (DualNumber S)) :
    g ∈ (red).ker ↔ (e g.val.1.val).fst = 1 ∧ g.val.2.val.fst = 1 := by
  rw [dualNumberTensor_fst]
  exact ⟨fun h => ⟨congrArg (fun x : σ.Points S => x.val.1.val) h,
      congrArg (fun x : σ.Points S => x.val.2.val) h⟩,
    fun h => Subtype.ext (Prod.ext (Units.ext h.1) (Units.ext h.2))⟩

private theorem dualKernel_mem_lie (g : (red).ker) :
    (e g.val.val.1.val).snd ∈ (τ).similitudeLieAlgebra := by
  obtain ⟨h₁, _⟩ := (mem_dualKernel_iff σ g.val).mp g.property
  have hg := congrArg (fun x => (e x).snd)
    (((D).mem_similitudes_iff g.val.val).mp g.val.property)
  change (e (g.val.val.1.val * D g.val.val.1.val)).snd =
    (e (Algebra.TensorProduct.includeLeftRingHom (R := k) g.val.val.2.val)).snd at hg
  rw [_root_.map_mul, dualNumberTensor_involution, dualNumberTensor_scalar] at hg
  change (e g.val.val.1.val).fst * τ (e g.val.val.1.val).snd +
      (e g.val.val.1.val).snd * τ (e g.val.val.1.val).fst =
      algebraMap S (S ⊗[k] A) g.val.val.2.val.snd at hg
  rw [h₁, (τ).apply_one, one_mul, mul_one, add_comm] at hg
  exact ((τ).mem_similitudeLieAlgebra_iff _).mpr ⟨_, hg⟩

private theorem dualKernel_snd_injective
    (hS : Function.Injective (algebraMap S (S ⊗[k] A))) :
    Function.Injective (fun g : (red).ker => (e g.val.val.1.val).snd) := by
  intro g h hgh
  obtain ⟨hg₁, hg₂⟩ := (mem_dualKernel_iff σ g.val).mp g.property
  obtain ⟨hh₁, hh₂⟩ := (mem_dualKernel_iff σ h.val).mp h.property
  have he : e g.val.val.1.val = e h.val.val.1.val :=
    TrivSqZeroExt.ext (hg₁.trans hh₁.symm) hgh
  have hunit : g.val.val.1 = h.val.val.1 := Units.ext ((e).injective he)
  have hc : Algebra.TensorProduct.includeLeftRingHom (R := k) (B := A) g.val.val.2.val =
      Algebra.TensorProduct.includeLeftRingHom (R := k) (B := A) h.val.val.2.val := by
    have hg := ((D).mem_similitudes_iff g.val.val).mp g.val.property
    have hh := ((D).mem_similitudes_iff h.val.val).mp h.val.property
    calc
      _ = g.val.val.1.val * D g.val.val.1.val := hg.symm
      _ = h.val.val.1.val * D h.val.val.1.val := by rw [hunit]
      _ = _ := hh
  have hm := congrArg (fun x => (e x).snd) hc
  simp only [dualNumberTensor_scalar, TrivSqZeroExt.snd_mk] at hm
  exact Subtype.ext (Subtype.ext (Prod.ext hunit
    (Units.ext (TrivSqZeroExt.ext (hg₂.trans hh₂.symm) (hS hm)))))

private theorem dualKernel_snd_surjective (X : (τ).similitudeLieAlgebra) :
    ∃ g : (red).ker, (e g.val.val.1.val).snd = X.val := by
  obtain ⟨c, hc⟩ := ((τ).mem_similitudeLieAlgebra_iff X.val).mp X.property
  let a := Units.map (e).symm.toMonoidHom (infinitesimalUnit X.val)
  let m := infinitesimalUnit c
  have ha : e a.val = (1, X.val) := (e).apply_symm_apply _
  have hmem : (a, m) ∈ (D).similitudes := by
    apply ((D).mem_similitudes_iff _).mpr
    apply (e).injective
    change e (a.val * D a.val) = e (Algebra.TensorProduct.includeLeftRingHom (R := k) m.val)
    rw [_root_.map_mul, dualNumberTensor_involution, ha, dualNumberTensor_scalar]
    apply TrivSqZeroExt.ext
    · change 1 * τ 1 = algebraMap S (S ⊗[k] A) 1
      rw [(τ).apply_one, mul_one, _root_.map_one]
    · change 1 * τ X.val + X.val * τ 1 = algebraMap S (S ⊗[k] A) c
      rw [(τ).apply_one, one_mul, mul_one, add_comm]
      exact hc
  let g : σ.Points (DualNumber S) := ⟨(a, m), hmem⟩
  refine ⟨⟨g, (mem_dualKernel_iff σ g).mpr ⟨?_, rfl⟩⟩, ?_⟩
  · exact congrArg TrivSqZeroExt.fst ha
  · exact congrArg TrivSqZeroExt.snd ha

/-- The first-order coefficient identifies the reduction kernel with the additive
similitude Lie algebra. -/
def dualKernelEquiv (hS : Function.Injective (algebraMap S (S ⊗[k] A))) :
    (red).ker ≃* Multiplicative (τ).similitudeLieAlgebra := by
  let f : (red).ker →* Multiplicative (τ).similitudeLieAlgebra :=
    { toFun := fun g => Multiplicative.ofAdd ⟨_, dualKernel_mem_lie σ g⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (e 1).snd = 0
        rw [_root_.map_one]
        rfl
      map_mul' := fun g h => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (e (g.val.val.1.val * h.val.val.1.val)).snd =
          (e g.val.val.1.val).snd + (e h.val.val.1.val).snd
        rw [_root_.map_mul, DualNumber.snd_mul, (mem_dualKernel_iff σ g.val).mp g.property |>.1,
          (mem_dualKernel_iff σ h.val).mp h.property |>.1, one_mul, mul_one, add_comm] }
  exact MulEquiv.ofBijective f
    ⟨fun _ _ hgh => dualKernel_snd_injective σ hS (congrArg (fun X => X.toAdd.val) hgh),
      fun X => by
        obtain ⟨g, hg⟩ := dualKernel_snd_surjective σ X.toAdd
        exact ⟨g, Multiplicative.toAdd.injective (Subtype.ext hg)⟩⟩

theorem dualKernelEquiv_val (hS : Function.Injective (algebraMap S (S ⊗[k] A)))
    (g : (red).ker) :
    (dualKernelEquiv σ hS g).toAdd.val = (e g.val.val.1.val).snd := rfl

end Langlands.Shimura.AlgebraInvolution
