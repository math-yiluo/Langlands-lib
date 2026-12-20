import Langlands.Endoscopy.CoTempered.PairedTrace
import Langlands.Representation.Smooth.Schur.Proof

/-! # Scalars of the paired Levi extensions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairedExtension
open Langlands.Endoscopy.Classification HarmonicAnalysis BaseChange Packet
open Induction.BinaryTensor
open scoped TensorProduct Classical

universe u v w i g r o

private theorem compare_scalar {H : Type g} [Group H] [TopologicalSpace H]
    {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V)
    (ha : IsAdmissible π) (hi : π.IsIrreducible) (θ : H ≃ₜ* H)
    (E : Representation.Equiv (π.comp θ.symm.toMonoidHom) π)
    (T : V ≃ₗ[ℂ] V) (ht : ∀ m v, T (π m v) = π (θ m) (T v)) :
    ∃ z : ℂ, E.toLinearMap = z • T.toLinearMap := by
  let F : π.IntertwiningMap π :=
    { toLinearMap := T.symm.toLinearMap.comp E.toLinearMap
      isIntertwining' m := by
        refine LinearMap.ext fun v => ?_
        change T.symm (E (π m v)) = π m (T.symm (E v))
        apply T.injective
        rw [ht, T.apply_symm_apply, T.apply_symm_apply]
        have h := LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' (θ m)) v
        change E (π (θ.symm (θ m)) v) = π (θ m) (E v) at h
        rwa [θ.symm_apply_apply] at h }
  obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism π ha hi F
  refine ⟨z, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun A : π.IntertwiningMap π => A v) hz
  change T.symm (E v) = z • v at h
  change E v = z • T v
  exact (T.apply_symm_apply _).symm.trans ((congrArg T h).trans (map_smul T z v))

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {G X : LocalGroup.{g}}
  {gl : LocalGroup.Irr.{g,r} X}

namespace Model
variable (M : Model B x G X gl)
    (U : X.model gl ≃ₗ[ℂ] X.model gl) (ε : (B.group x).X)

theorem scalars (θ : MulAut X.X) (hl : M.Lifts θ ε)
    (hu : ∀ g v, U ((X.model gl).representation g v) =
      (X.model gl).representation (θ g) (U v)) :
    ∃ z : (B.packet x).Support → ℂ, ∀ c, (M.op c).extension.toLinearMap =
      z c • TensorProduct.map U.toLinearMap (((B.group x).model c.val).representation ε) := by
  refine Classical.axiomOfChoice (r := fun c (z : ℂ) => (M.op c).extension.toLinearMap =
    z • TensorProduct.map U.toLinearMap (((B.group x).model c.val).representation ε)) ?_
  intro c
  let ρ := ((B.group x).model c.val).representation
  let D : (B.group x).model c.val ≃ₗ[ℂ] (B.group x).model c.val :=
    { toLinearMap := ρ ε
      invFun := ρ ε⁻¹
      left_inv := ρ.inv_self_apply ε
      right_inv := ρ.self_inv_apply ε }
  refine compare_scalar _ (M.adm c) (M.simple c) M.w.act (M.op c).extension
    (TensorProduct.congr U D) ?_
  intro m
  rw [hl m]
  intro v
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [levi, external_tmul, TensorProduct.congr_tmul, hu]
    congr 1
    change ρ ε (ρ m.2 b) = ρ (ε * m.2 * ε⁻¹) (ρ ε b)
    rw [map_mul, Module.End.mul_apply, ρ.inv_self_apply, map_mul, Module.End.mul_apply]

variable (z : (B.packet x).Support → ℂ)
    (hz : ∀ c, (M.op c).extension.toLinearMap =
      z c • TensorProduct.map U.toLinearMap (((B.group x).model c.val).representation ε))

include hz in
theorem covariance (s : A (B.P x).I) (hc : M.Compatible s ε)
    (he : B.C.kind (B.P x).group = .evenO) :
    B.S.ComponentTests (B.P x).group ∧
    ∃ (t : B.S.DetTwist (B.P x).group) (a : t.PacketAction (B.packet x)), ∀ j,
      z ((B.packet x).toSupport (a.perm j)) =
        parityCharacter ((B.P x).family.det s) * z ((B.packet x).toSupport j) := by
  obtain ⟨tests, det, t, a, h⟩ := hc he
  refine ⟨tests, t, a, fun j => ?_⟩
  let c := (B.packet x).toSupport j
  let d := (B.packet x).toSupport (a.perm j)
  obtain ⟨e, heq, hcomm⟩ := h j
  let ρ := ((B.group x).model d.val).representation
  let D : (B.group x).model d.val ≃ₗ[ℂ] (B.group x).model d.val :=
    { toLinearMap := ρ ε
      invFun := ρ ε⁻¹
      left_inv := ρ.inv_self_apply ε
      right_inv := ρ.self_inv_apply ε }
  let F := TensorProduct.congr U (e.trans D)
  let χ := parityCharacter ((B.P x).family.det s)
  have hall : ∀ v, (z d) • F v = (χ * z c) • F v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add, smul_add, hv, hw, smul_add]
    | tmul v w =>
      have hj := hcomm (v ⊗ₜ[ℂ] w)
      change TensorProduct.map LinearMap.id e.toLinearMap
        ((M.op c).extension.toLinearMap (v ⊗ₜ[ℂ] w)) =
          (M.op d).extension.toLinearMap
            (TensorProduct.map LinearMap.id e.toLinearMap (v ⊗ₜ[ℂ] w)) at hj
      rw [hz, hz] at hj
      simp only [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, heq, det, TensorProduct.tmul_smul, smul_smul] at hj
      rw [mul_comm χ]
      exact hj.symm
  have := CharacterSeparation.nontrivial_of_isIrreducible (M.simple c)
  obtain ⟨v, hv⟩ := exists_ne (0 : X.model gl ⊗[ℂ] (B.group x).model c.val)
  exact smul_left_injective ℂ (show F v ≠ 0 from fun h0 =>
    hv (F.injective (h0.trans (map_zero F).symm))) (hall v)

include hz in
theorem trace_compute (f : SchwartzBruhat X.X)
    (hf : twistedDistribution X.haar (X.model gl).representation gl.property U.toLinearMap f = 1)
    (h : SchwartzBruhat (B.group x).X) :
    M.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h) =
    (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
      ∑ j, B.sign x j (B.P x).sArthur *
        (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) := by
  let := M.countGL
  let := M.countRes
  unfold trace
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (_ * ·) ?_
  let c := (B.packet x).toSupport j
  dsimp only
  rw [hz, twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [twisted_tensor X (B.group x) (X.model gl).representation
    ((B.group x).model c.val).representation gl.property c.val.property (M.adm c),
    hf, one_mul, twisted_translate]
  rfl

theorem actsBy_of_eq (c : (B.packet x).Support)
    (T : Module.End ℂ ((X.model gl) ⊗[ℂ] (B.group x).model c.val))
    (h : (M.op c).extension.toLinearMap = T) : M.ActsBy c T := by
  subst T
  exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Cancel the lift in a normalization using the inverse action on sections. -/
theorem paired_cancel (c : (B.packet x).Support) (b : ℂ)
    (h : M.ActsBy c (b • levi B x gl c (1, ε)))
    (hn : ∀ (f : (M.inducing c).Sec) g, ((M.op c).normalized f).1.1 g =
      levi B x gl c (1, ε)⁻¹ (f.1.1 g)) (f : (M.inducing c).Sec) (g : G.X) :
    (M.paired c f).1.1 g = b • f.1.1 g := by
  exact (h.2.2 f g).trans ((congrArg (b • levi B x gl c (1, ε)) (hn f g)).trans
    (congrArg (b • ·) ((levi B x gl c).self_inv_apply (1, ε) (f.1.1 g))))

end Model

/-- Isolate one full character, keeping all occurrences in its fibre. -/
theorem recover (s : A (B.P x).I) (z : (B.packet x).Support → ℂ)
    (he : ∀ h, (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
      ∑ j, B.sign x j (B.P x).sArthur *
        (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) =
      B.S.distribution (B.P x) (B.packet x) s h)
    (c : (B.packet x).Support) (hw : weight B x c ≠ 0) (b : ℂ)
    (hb : ∀ j, (B.packet x).toSupport j = c → B.sign x j s = b) : z c = b := by
  obtain ⟨h, hh⟩ := separate_test (B.group x)
    (fun d : (B.packet x).Support => d.val) Subtype.val_injective
    (fun d => if d = c then 1 else 0)
  have hi : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  have ht (j : (B.packet x).Occ) :
      (B.group x).theta ((B.packet x).label j) h =
        if (B.packet x).toSupport j = c then 1 else 0 := hh ((B.packet x).toSupport j)
  have ha (j : (B.packet x).Occ) :
      B.sign x j (s + (B.P x).sArthur) = B.sign x j s * B.sign x j (B.P x).sArthur := by
    unfold PacketTable.sign
    rw [map_add, AddChar.map_add_eq_mul]
  have e : ∑ j, B.sign x j (B.P x).sArthur *
        (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) =
      ∑ j, B.sign x j (s + (B.P x).sArthur) * (B.group x).theta ((B.packet x).label j) h :=
    mul_left_cancel₀ hi (he h)
  apply mul_left_cancel₀ hw
  unfold weight
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht]
    split
    · rename_i hj
      rw [hj, mul_one]
    · rw [zero_mul, mul_zero, mul_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht, ha]
    split
    · rename_i hj
      rw [hb j hj, mul_one, mul_comm]
    · rw [mul_zero, zero_mul]

end Langlands.Endoscopy.CoTempered.PairedExtension
