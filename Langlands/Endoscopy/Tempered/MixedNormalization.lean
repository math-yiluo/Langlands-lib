import Langlands.Endoscopy.Tempered.MixedNormalizationStatement
import Langlands.Endoscopy.Tempered.SupportedPowers
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof
import Langlands.Endoscopy.CoTempered.LeviProductProof
import Langlands.Endoscopy.ECR.ParabolicDescentProof
import Langlands.Representation.TensorProduct.MultiplicityCancellation

/-! # Recovering the shifted action by joint normalization -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable MeasureTheory HarmonicAnalysis BaseChange
open Whittaker CoTempered.PairedExtension Induction.BinaryTensor
open scoped Classical TensorProduct
universe u v w i g r o a

namespace MixedNormalization
open MixedLevi
open CoTempered.LeviProduct (weighted)

section Binary
variable {G H : Type*} [Group G] [Group H] {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ G V) (ρ : Representation ℂ H Z)
    (τ : (G × H) ≃* (G × H)) (θ : G ≃* G) (ε : H)
    (hτ : ∀ m, τ m = (θ m.1, ε * m.2 * ε⁻¹))
    (E : Representation.Equiv ((external π ρ).comp τ.symm.toMonoidHom) (external π ρ))

include hτ E in
private theorem transport (m : G × H) :
    E.toLinearMap.comp (external π ρ m) =
      (external π ρ (θ m.1, ε * m.2 * ε⁻¹)).comp E.toLinearMap := by
  have h := E.isIntertwining' (τ m)
  change E.toLinearMap.comp (external π ρ (τ.symm (τ m))) =
    (external π ρ (τ m)).comp E.toLinearMap at h
  rwa [τ.symm_apply_apply, hτ] at h

include hτ E in
private theorem compare [TopologicalSpace G] [TopologicalSpace H]
    (ha : IsAdmissible (external π ρ)) (hi : (external π ρ).IsIrreducible)
    (U : Extension θ π) :
    ∃ z : ℂ, E.toLinearMap = z • TensorProduct.map U.toLinearMap (ρ ε) := by
  let D : Z ≃ₗ[ℂ] Z :=
    { toLinearMap := ρ ε
      invFun := ρ ε⁻¹
      left_inv := ρ.inv_self_apply ε
      right_inv := ρ.self_inv_apply ε }
  let F := TensorProduct.congr U.toLinearEquiv D
  have intertwine (m : G × H) (v) : F (external π ρ m v) =
      external π ρ (θ m.1, ε * m.2 * ε⁻¹) (F v) := by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      have hx : U (π m.1 x) = π (θ m.1) (U x) := LinearMap.congr_fun (U.isIntertwining' m.1) x
      change U (π m.1 x) ⊗ₜ[ℂ] ρ ε (ρ m.2 y) =
        π (θ m.1) (U x) ⊗ₜ[ℂ] ρ (ε * m.2 * ε⁻¹) (ρ ε y)
      rw [hx, map_mul, Module.End.mul_apply, ρ.inv_self_apply, map_mul, Module.End.mul_apply]
  let A : (external π ρ).IntertwiningMap (external π ρ) :=
    { toLinearMap := F.symm.toLinearMap.comp E.toLinearMap
      isIntertwining' m := by
        refine LinearMap.ext fun v => ?_
        change F.symm (E (external π ρ m v)) = external π ρ m (F.symm (E v))
        apply F.injective
        rw [intertwine, F.apply_symm_apply, F.apply_symm_apply]
        exact LinearMap.congr_fun (transport π ρ τ θ ε hτ E m) v }
  obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism _ ha hi A
  refine ⟨z, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun f : (external π ρ).IntertwiningMap (external π ρ) => f v) hz
  change F.symm (E v) = z • v at h
  change E v = z • F v
  rw [← map_smul, ← h, F.apply_symm_apply]

private theorem binarySimple [TopologicalSpace G] (ha : IsAdmissible π)
    (hi : π.IsIrreducible) (hr : ρ.IsIrreducible) : (external π ρ).IsIrreducible :=
  TwoFactorExternalTensor.irreducible π ρ fun f =>
    (admissibleSchur_scalarEndomorphism π ha hi f).exists

private theorem period [TopologicalSpace G] (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (U : Extension θ π) {m : ℕ} (hm : ∀ x, (⇑θ)^[m] x = x)
    (ℓ : Module.Dual ℂ V) (hn : ℓ ≠ 0) (hf : ℓ.comp U.toLinearMap = ℓ) :
    U.toLinearMap ^ m = 1 := by
  have hu (x v) : U.toLinearMap (π x v) = π (θ x) (U.toLinearMap v) :=
    LinearMap.congr_fun (U.isIntertwining' x) v
  have iter (k : ℕ) (x v) : (U.toLinearMap ^ k) (π x v) =
      π ((⇑θ)^[k] x) ((U.toLinearMap ^ k) v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hu, Function.iterate_succ_apply',
        Module.End.mul_apply]
  let A : π.IntertwiningMap π :=
    { toLinearMap := U.toLinearMap ^ m
      isIntertwining' x := by
        refine LinearMap.ext fun v => ?_
        simpa only [LinearMap.comp_apply, hm] using iter m x v }
  obtain ⟨b,hb,_⟩ := admissibleSchur_scalarEndomorphism π ha hi A
  have he (v : V) : (U.toLinearMap ^ m) v = b • v :=
    congrArg (fun T : π.IntertwiningMap π => T v) hb
  have fixed (k : ℕ) (v : V) : ℓ ((U.toLinearMap ^ k) v) = ℓ v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (LinearMap.congr_fun hf _).trans ih
  have h1 : b = 1 := by
    apply smul_left_injective ℂ hn
    change b • ℓ = (1 : ℂ) • ℓ
    rw [one_smul]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.smul_apply, ← map_smul, ← he, fixed]
  exact LinearMap.ext fun v => (he v).trans (by rw [h1, one_smul, Module.End.one_apply])

private theorem tensorPeriod {m : ℕ} (U : Module.End ℂ V) (hu : U ^ m = 1)
    (hε : ε ^ 2 = 1) : TensorProduct.map U (ρ ε) ^ (m * 2) = 1 := by
  have ht (k : ℕ) (x : V) (y : Z) : (TensorProduct.map U (ρ ε) ^ k) (x ⊗ₜ[ℂ] y) =
      (U ^ k) x ⊗ₜ[ℂ] (ρ ε ^ k) y := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, ih, TensorProduct.map_tmul]
  refine LinearMap.ext fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [ht, pow_mul U, hu, one_pow, ← map_pow, Nat.mul_comm, pow_mul, hε, one_pow, map_one]
    rfl

private theorem bound {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    {A F : Module.End ℂ Y} {z : ℂ} (hz : A = z • F) {n m : ℕ}
    (hn : 0 < n) (ha : A ^ n = 1) (hm : 0 < m) (hf : F ^ m = 1) : ‖z‖ ≤ 1 := by
  have eq : A ^ (n * m) = 1 := by rw [pow_mul, ha, one_pow]
  have h1 : z ^ (n * m) = 1 := by
    apply smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ Y) ≠ 0)
    have h : F ^ (n * m) = 1 := by rw [Nat.mul_comm, pow_mul, hf, one_pow]
    rw [hz, smul_pow, h] at eq
    exact eq.trans (one_smul ℂ _).symm
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos hn hm).ne' zero_le_one
  rw [← norm_pow, h1, norm_one, one_pow]

end Binary

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : B.ProperInduction x)
    (L : B.GeneralLinear)

private theorem glSimple : (p.glModel L).IsIrreducible := by
  let : ∀ j, (L.factor (p.gl j)).representation.IsIrreducible :=
    fun j => (L.rep (p.gl j)).val.exists_eq.choose_spec.1
  exact FiniteTensor.isIrreducible_external (fun j => (L.factor (p.gl j)).representation)
    (fun j φ => (admissibleSchur_scalarEndomorphism _ (L.rep (p.gl j)).property
      (L.rep (p.gl j)).val.exists_eq.choose_spec.1 φ).exists)

set_option maxHeartbeats 1600000

private theorem simple (c : p.Class) : (p.inducing L c).IsIrreducible := by
  exact binarySimple (p.glModel L) ((B.group p.residual).model c.val).representation
    (p.glModel_admissible L) (glSimple p L) c.val.val.exists_eq.choose_spec.1

private theorem fibreWeight (ha : (B.P x).sArthur = 0) (k : (B.packet x).Occ) :
    weight B x ((B.packet x).toSupport k) ≠ 0 := by
  let J := Finset.univ.filter fun j => (B.packet x).toSupport j = (B.packet x).toSupport k
  have hJ : J.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  unfold weight
  rw [← Finset.sum_filter]
  simp only [ha, sign, map_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hJ).ne'

variable {p L} {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    {θ : p.GLProduct L ≃ₜ* p.GLProduct L} (U : Extension θ.toMulEquiv (p.glModel L))
    (ε : (B.group p.residual).X) (z : p.Class → ℂ)
    (hz : ∀ c, (T c).extension.toLinearMap = z c • TensorProduct.map U.toLinearMap
      (((B.group p.residual).model c.val).representation ε))

set_option maxHeartbeats 4500000 in
private theorem scalars (hl : ∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) :
    ∃ z : p.Class → ℂ, ∀ c, (T c).extension.toLinearMap = z c • TensorProduct.map U.toLinearMap
      (((B.group p.residual).model c.val).representation ε) := by
  refine Classical.axiomOfChoice (r := fun c (b : ℂ) => (T c).extension.toLinearMap =
    b • TensorProduct.map U.toLinearMap (((B.group p.residual).model c.val).representation ε)) ?_
  intro c
  exact MixedNormalization.compare (p.glModel L) ((B.group p.residual).model c.val).representation
    w.act.toMulEquiv θ.toMulEquiv ε hl (T c).extension (p.inducing_admissible L c)
    (simple p L c) U

variable [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]

include hz in
set_option maxHeartbeats 1600000 in
private theorem product (f : SchwartzBruhat (p.GLProduct L))
    (h : SchwartzBruhat (B.group p.residual).X) :
    MixedLevi.trace T ε f h = twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
      U.toLinearMap f * ((↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
        ∑ j, B.sign p.residual j (B.P p.residual).sArthur *
          (z ((B.packet p.residual).toSupport j) *
            (B.group p.residual).theta ((B.packet p.residual).label j) h)) := by
  unfold MixedLevi.trace
  conv_rhs =>
    rw [mul_left_comm]
    rhs
    rw [Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  let c := (B.packet p.residual).toSupport j
  dsimp only
  rw [hz, twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [twisted_tensor (blocks p L) (B.group p.residual) (p.glModel L)
    ((B.group p.residual).model c.val).representation (p.glModel_admissible L)
    c.val.property (p.inducing_admissible L c), twisted_translate]
  rw [mul_left_comm (z _), mul_left_comm]
  rfl

private theorem signs (s : A (B.P x).I) (ha : (B.P x).sArthur = 0)
    (z : (B.packet x).Support → ℂ) (ht : SupportedPowers.TraceAt B x s z)
    (ref : B.S.ReferenceComponents (B.packet x))
    (hp : ∀ j k, (B.packet x).label j = (B.packet x).label k →
      (B.packet x).pairing j = (B.packet x).pairing k)
    (alt : B.C.kind (B.P x).group = .evenO →
      (∀ h, B.S.OnComponent ((B.P x).family.det s + 1) h → weighted B x z h = 0) ∨
        (∀ c, ‖z c‖ ≤ 1)) :
    ∀ k, z ((B.packet x).toSupport k) = B.sign x k s := by
  have hs (k j) (h : (B.packet x).toSupport j = (B.packet x).toSupport k) :
      B.sign x j s = B.sign x k s := by
    unfold PacketTable.sign
    rw [hp j k (congrArg Subtype.val h)]
  by_cases hpow : ∀ c, ‖z c‖ ≤ 1
  · exact fun k => (supportedPowers.{u,v,w,i,g,max g r,o,g,max g r} B x s ha ref).1
      z ht (fun _ => Or.inl hpow) k (hs k)
  have hall (h : B.S.Test (B.P x).group) :
      weighted B x z h = B.S.distribution (B.P x) (B.packet x) s h := by
    by_cases ho : B.C.kind (B.P x).group = .evenO
    case neg => exact ht h (fun e => (ho e).elim)
    obtain ⟨tests,t,⟨a⟩⟩ := ref ho
    have outside := (alt ho).resolve_right hpow
    obtain ⟨h₁, h₂, on₁, on₂, add⟩ := tests.split ((B.P x).family.det s) h
    have left : weighted B x z h₁ = B.S.distribution (B.P x) (B.packet x) s h₁ :=
      ht h₁ (B.S.support_of_component on₁)
    have right := outside h₂ on₂
    have hdet : (B.P x).family.det (s + (B.P x).sArthur) =
        (B.P x).family.det s := by rw [map_add, (B.P x).det_sArthur, add_zero]
    have hv := a.vanish t.commutes_single (s + (B.P x).sArthur)
      (f := h₂) (by rw [hdet]; exact on₂)
    rw [ECR.Spectrum.weightedValue_single] at hv
    have aux (z' : (B.packet x).Occ → ℂ) :
        (∑ j, z' j * B.S.theta (B.P x).group ((B.packet x).label j) h) =
          (∑ j, z' j * B.S.theta (B.P x).group ((B.packet x).label j) h₁) +
          ∑ j, z' j * B.S.theta (B.P x).group ((B.packet x).label j) h₂ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [add, mul_add]
    unfold weighted ECR.Spectrum.distribution at *
    simp only [← mul_assoc] at left right ⊢
    rw [aux, aux (fun j => (B.packet x).pairing j
      ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))),
      hv, add_zero, mul_add, left, right, add_zero]
  exact fun k => recover (B := B) (x := x) s z hall _ (fibreWeight ha k) _ (hs k)

private theorem twist_equiv (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (reg : (B.group x).haar.Regular) (hi : B.Independent x)
    (tests : B.S.ComponentTests (B.P x).group)
    (χ : (B.group x).X →* ℂˣ) (hχ : ∀ y, (χ y : ℂ) = if y ∈ (B.group x).identity then 1 else -1)
    (t : B.S.DetTwist (B.P x).group) (c d : (B.packet x).Support) (hd : d.val = t.twist c.val) :
    ∃ e : (B.group x).model c.val ≃ₗ[ℂ] (B.group x).model d.val,
      ∀ y v, e (((B.group x).model c.val).representation y v) =
        parityCharacter (B.S.component (B.P x).group y) •
          ((B.group x).model d.val).representation y (e v) := by
  obtain ⟨t', ht⟩ := (Tempered.residualSpectrum B x reg).2.2 χ hχ
  have hclass : t'.twist d.val = c.val := by
    rw [hd]
    refine Eq.trans ?_ (t.involutive c.val)
    apply LinearIndependent.injective hi
    funext h
    obtain ⟨h₀, h₁, on₀, on₁, ha⟩ := tests.split 0 h
    rw [ha, ha (t.twist _), t'.trace _ _ _ on₀, t'.trace _ _ _ on₁,
      t.trace (t.twist c.val) _ _ on₀, t.trace (t.twist c.val) _ _ on₁]
  have eq := ht d.val
  rw [hclass] at eq
  obtain ⟨e⟩ := eq
  refine ⟨e.toLinearEquiv, fun y v => ?_⟩
  have sign : (χ y : ℂ) = parityCharacter (B.S.component (B.P x).group y) := by
    rw [hχ]
    change _ = parityCharacter (if y ∈ (B.group x).identity then 0 else 1)
    by_cases h : y ∈ (B.group x).identity <;> simp [h, parityCharacter]
  rw [← sign]
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' y) v

omit [∀ j, SecondCountableTopology (L.points (p.gl j))] in
include hz in
set_option maxHeartbeats 2600000 in
private theorem compatible (s : A (B.P p.residual).I)
    (hc : ResidualComponent B p.residual s ε)
    (hval : ∀ j, z ((B.packet p.residual).toSupport j) = B.sign p.residual j s) :
    Compatible T s ε := by
  intro ho
  rcases hc with ⟨hn, _⟩ | ⟨_, hi, tests, ⟨t, ⟨a⟩⟩, χ, u, hχ, hu, _, hε⟩
  · exact (hn ho).elim
  have det : B.S.component (B.P p.residual).group ε = (B.P p.residual).family.det s := by
    rw [hε]
    split
    · next hs =>
      change (if (1 : (B.group p.residual).X) ∈ (B.group p.residual).identity then 0 else 1) = _
      have h1 : (1 : (B.group p.residual).X) ∈ (B.group p.residual).identity :=
        (B.group p.residual).identity.one_mem
      rw [ite_eq_left h1]
      exact Eq.symm (show (B.P p.residual).family.det s = 0 from hs)
    · next hs =>
      change (if u ∈ (B.group p.residual).identity then 0 else 1) = _
      rw [ite_eq_right hu]
      exact ((show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) _ hs).symm
  refine ⟨tests, det, t, a, fun j => ?_⟩
  let c := (B.packet p.residual).toSupport j
  let d := (B.packet p.residual).toSupport (a.perm j)
  have reg : (B.group p.residual).haar.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨e, heq⟩ := twist_equiv B p.residual reg hi tests χ hχ t c d (a.label j)
  refine ⟨e, heq, fun v => ?_⟩
  have hz' : z d = parityCharacter ((B.P p.residual).family.det s) * z c :=
    (hval (a.perm j)).trans ((a.weight j s).trans (congrArg (_ * ·) (hval j).symm))
  change TensorProduct.map LinearMap.id e.toLinearMap ((T c).extension.toLinearMap v) =
    (T d).extension.toLinearMap (TensorProduct.map LinearMap.id e.toLinearMap v)
  rw [hz c, hz d, hz']
  induction v using TensorProduct.inductionOn with
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul v u =>
    simp only [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, heq, det, TensorProduct.tmul_smul, smul_smul]
    rw [mul_comm (z c)]

omit [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X] in
include hz in
set_option maxHeartbeats 2500000 in
private theorem bounds (hε : ε ^ 2 = 1)
    (hθ : ∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m)
    (hf : ∃ ℓ : Module.Dual ℂ (space p L), ℓ ≠ 0 ∧ ℓ.comp U.toLinearMap = ℓ)
    (hT : ∀ c, ∃ n : ℕ, 0 < n ∧ (T c).extension.toLinearMap ^ n = 1) : ∀ c, ‖z c‖ ≤ 1 := by
  obtain ⟨m,hm,h₁⟩ := hθ
  obtain ⟨ℓ,hn,h₂⟩ := hf
  have hu := period (p.glModel L) θ.toMulEquiv (p.glModel_admissible L) (glSimple p L)
    U (m := m) h₁ ℓ hn h₂
  intro c
  obtain ⟨n,hp,h₃⟩ := hT c
  have := CharacterSeparation.nontrivial_of_isIrreducible (simple p L c)
  exact bound (hz c) hp h₃ (Nat.mul_pos hm (by decide : 0 < 2))
    (tensorPeriod ((B.group p.residual).model c.val).representation ε U.toLinearMap hu hε)

private theorem unrestricted (s : A (B.P x).I) (z : (B.packet x).Support → ℂ)
    (hval : ∀ j, z ((B.packet x).toSupport j) = B.sign x j s) (h : B.S.Test (B.P x).group) :
    weighted B x z h = B.S.distribution (B.P x) (B.packet x) s h := by
  unfold weighted ECR.Spectrum.distribution
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [hval, add_comm s, map_add, AddChar.map_add_eq_mul, mul_assoc]
  rfl

end MixedNormalization

open MixedNormalization MixedLevi
open CoTempered.LeviProduct (weighted)

set_option maxHeartbeats 7600000 in
theorem mixedNormalization : MixedNormalizationStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x p L _ _ P w T θ ε hl y Q U s temp ha ecr rc hp Φ
    H stable joint src dst norm f g hΦ hg hm alt
  have hf : Φ f ≠ 0 := hΦ.trans_ne hg
  have he := ecr y rfl p.smaller temp
  have htest (h) (hh : B.S.Support (B.P y) s h) :
      ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
        (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
        MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j) := by
    obtain ⟨n,k,hk,rel,hj⟩ := hm h hh
    refine ⟨n,k,hk,rel,?_⟩
    rw [hΦ]
    exact norm f h g n k hj
  obtain ⟨z, hz⟩ := scalars (p := p) (L := L) (w := w) (θ := θ) T U ε hl
  have prod (f' h) : MixedLevi.trace T ε f' h = Φ f' * weighted B y z h :=
    MixedNormalization.product (p := p) (L := L) (w := w) (θ := θ) T U ε z hz f' h
  have ht : SupportedPowers.TraceAt B y s z := by
    intro h hh
    obtain ⟨n,k,hk,hrel,hprod⟩ := htest h hh
    have rel : ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n := by
      by_cases h1 : n = 1
      · rw [ECR.Parabolic.TensorRelation, ite_eq_left h1]
        exact he s
      exact hrel h1
    rw [rel.apply hh hk] at hprod
    exact mul_left_cancel₀ hf ((prod f h).symm.trans hprod)
  have ref : B.S.ReferenceComponents (B.packet y) := by
    rcases rc with ⟨hn,_⟩ | ⟨_,_,tests,act,_⟩
    · exact fun ho => (hn ho).elim
    · exact fun _ => ⟨tests,act⟩
  have hval : ∀ j, z (Q.toSupport j) = B.sign y j s := by
    refine signs (B := B) (x := y) s ha z ht ref hp ?_
    intro ho
    rcases alt ho with hc | ⟨hθ,hu,hT⟩
    · left
      intro h hh
      have hj : joint (src f h) (dst g 0 Fin.elim0) := by
        simp only [dst, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
        exact hc h hh
      have eq := norm f h g 0 Fin.elim0 hj
      rw [prod, ← hΦ] at eq
      simpa using mul_left_cancel₀ hf eq
    · right
      have hε : ε ^ 2 = 1 := by
        rcases rc with ⟨_,h₁⟩ | ⟨_,_,_,_,χ,u,_,_,h₂,hε⟩
        · rw [h₁, one_pow]
        rw [hε]
        split
        · exact one_pow _
        · exact h₂
      exact bounds (p := p) (L := L) (w := w) (θ := θ) T U ε z hz hε hθ hu hT
  refine ⟨compatible (p := p) (L := L) (w := w) (θ := θ) T U ε z hz s rc hval, htest, ?_, ?_⟩
  · intro f' h
    exact (prod f' h).trans (congrArg (Φ f' * ·) (unrestricted (B := B) (x := y) s z hval h))
  intro j c
  exact (hz c).trans (congrArg (fun b : ℂ => b • TensorProduct.map U.toLinearMap
    (((B.group y).model c.val).representation ε)) (hval j))

end Langlands.Endoscopy.Tempered

