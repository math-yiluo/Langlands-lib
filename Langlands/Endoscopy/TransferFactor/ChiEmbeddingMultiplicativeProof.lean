import Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicative
import Langlands.Endoscopy.TransferFactor.DualTitsTwist
import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof

/-! # Proof of the multiplicativity of the χ-data embeddings (Langlands–Shelstad §2.6)

This module proves `ChiEmbeddingMultiplicativeStatement`. Galois actions `ρX`, `ρY` compatible
with a root pairing `P` (`IsGaloisRootPairing`) give a homomorphism `IsGaloisRootPairing.autHom`
from `Γ` to the automorphisms of `P`, with weight maps `ρX σ` and coweight maps `ρY σ⁻¹`. A
χ-data embedding then makes the splitting an instance of `TransferFactor.DualTits.TwistData`, and
the multiplication defect `t(u, v)` of LS Lemma 2.1.A of the twisted sections
`w ↦ n(ω_T(σ_w)) s₀(w)` is the 2-cocycle `t_p(σ_u, σ_v)` of the gauge of the base. By LS
Lemma 2.5.A (`ChiCochainCoboundary.chiCochainCoboundary_basePositive`) the coboundary of the
χ-data cochain `r_p` is the same sign, so the product `r_p(w) n(ω_T(σ_w)) s₀(w)` is
multiplicative.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Group Langlands.Group.RootBase Langlands.Endoscopy.Parameter
open DualTits

universe u v w x y

namespace IsGaloisRootPairing

section Aut

variable {Γ : Type y} [Group Γ] {ι : Type v} {X : Type w} [AddCommGroup X]
  {Y : Type x} [AddCommGroup Y] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {P : RootPairing ι ℤ X Y} (hP : IsGaloisRootPairing ρX ρY P)

/-- The index of the root `σ α_i`. -/
def rootIdx (σ : Γ) (i : ι) : ι :=
  (hP.root σ i).choose

theorem root_rootIdx (σ : Γ) (i : ι) : P.root (hP.rootIdx σ i) = ρX σ (P.root i) :=
  (hP.root σ i).choose_spec.1.symm

theorem coroot_rootIdx (σ : Γ) (i : ι) : P.coroot (hP.rootIdx σ i) = ρY σ (P.coroot i) :=
  (hP.root σ i).choose_spec.2.symm

theorem rootIdx_mul (σ τ : Γ) (i : ι) :
    hP.rootIdx (σ * τ) i = hP.rootIdx σ (hP.rootIdx τ i) :=
  P.root.injective (by
    rw [hP.root_rootIdx, hP.root_rootIdx, hP.root_rootIdx, map_mul, Module.End.mul_apply])

theorem rootIdx_one (i : ι) : hP.rootIdx 1 i = i :=
  P.root.injective (by rw [hP.root_rootIdx, map_one, Module.End.one_apply])

/-- The permutation of the roots by `σ`. -/
def rootPerm (σ : Γ) : ι ≃ ι where
  toFun := hP.rootIdx σ
  invFun := hP.rootIdx σ⁻¹
  left_inv i := by rw [← hP.rootIdx_mul, inv_mul_cancel, hP.rootIdx_one]
  right_inv i := by rw [← hP.rootIdx_mul, mul_inv_cancel, hP.rootIdx_one]

theorem bijective_apply {V : Type*} [AddCommGroup V] (ρ : Representation ℤ Γ V) (σ : Γ) :
    Function.Bijective (ρ σ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ρ σ⁻¹, fun z => ρ.inv_self_apply σ z, fun z => ρ.self_inv_apply σ z⟩

/-- The automorphism of the root pairing given by `σ ∈ Γ`: weight map `ρX σ`, coweight map
`ρY σ⁻¹`. -/
def aut (σ : Γ) : RootPairing.Aut P where
  weightMap := ρX σ
  coweightMap := ρY σ⁻¹
  indexEquiv := hP.rootPerm σ
  weight_coweight_transpose := by
    ext ν χ
    change P.toLinearMap (ρX σ χ) ν = P.toLinearMap χ (ρY σ⁻¹ ν)
    have e := hP.pairing σ χ (ρY σ⁻¹ ν)
    rwa [ρY.self_inv_apply] at e
  root_weightMap := by
    funext i
    exact (hP.root_rootIdx σ i).symm
  coroot_coweightMap := by
    funext i
    exact (hP.coroot_rootIdx σ⁻¹ i).symm
  bijective_weightMap := bijective_apply ρX σ
  bijective_coweightMap := bijective_apply ρY σ⁻¹

/-- The action of `Γ` on the root pairing. -/
def autHom : Γ →* RootPairing.Aut P where
  toFun := hP.aut
  map_one' := by
    ext z
    · change ρX 1 z = z
      rw [map_one]
      rfl
    · change ρY (1 : Γ)⁻¹ z = z
      rw [inv_one, map_one]
      rfl
    · exact hP.rootIdx_one z
  map_mul' σ τ := by
    ext z
    · change ρX (σ * τ) z = ρX σ (ρX τ z)
      rw [map_mul]
      rfl
    · change ρY (σ * τ)⁻¹ z = ρY τ⁻¹ (ρY σ⁻¹ z)
      rw [mul_inv_rev, map_mul]
      rfl
    · exact hP.rootIdx_mul σ τ z

theorem autHom_coweightMap (σ : Γ) : (hP.autHom σ).toHom.coweightMap = ρY σ⁻¹ :=
  rfl

theorem root_autHom_indexEquiv (σ : Γ) (i : ι) :
    P.root ((hP.autHom σ).indexEquiv i) = ρX σ (P.root i) :=
  hP.root_rootIdx σ i

end Aut

end IsGaloisRootPairing

namespace ChiEmbeddingMultiplicative

/-- In a commutative group, `a b c⁻¹ = g` and `g⁻¹ = g` give `a b g = c`. -/
theorem mul_eq_of_mul_inv_eq {G : Type*} [CommGroup G] {a b c g : G} (h : a * b * c⁻¹ = g)
    (hg : g⁻¹ = g) : a * b * g = c := by
  rw [← hg, ← h, mul_inv_rev, inv_inv, mul_comm c, mul_inv_cancel_left]

variable {ι : Type v} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]

/-- The gauge `basePositive P b` of a base is positivity for the base. -/
theorem basePositive_root_iff (P : RootPairing ι ℤ X Y) [P.IsReduced] (b : P.Base) (k : ι) :
    basePositive P b (P.root k) ↔ b.IsPos k := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  rw [isPos_iff_coroot_mem_closure b k]
  constructor
  · rintro ⟨l, hl, hc⟩
    rwa [P.root.injective hl] at hc
  · exact fun h => ⟨k, rfl, h⟩

/-- The sign `t(ω_u, g_u ω_v g_u⁻¹)` of LS Lemma 2.1.A, written over the roots of `P` by
`TwistData.titsSign_eq`, is the 2-cocycle `t_p(σ_u, σ_v)` of the gauge `p = basePositive P b`. -/
theorem titsSign_eq_gaugeTwoCocycle {W : Type u} [Group W] {n : ℕ}
    {grp : Subgroup (ComplexGL n × W)} {P : RootPairing ι ℤ X Y} [P.IsReduced] {b : P.Base}
    {Γ : Type y} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
    (hP : IsGaloisRootPairing ρX ρY P) {q : W →* Γ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : ι → Multiplicative ℂ →* ComplexGL n} {s₀ : W → ComplexGL n}
    (H : TwistData grp P b ρY hP.autHom q j x s₀) (u v : W) :
    titsSign b (H.omega u) (weylConj P (H.aut u) (H.omega v)) =
      gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P) (basePositive P b) (q u) (q v) := by
  classical
  rw [H.titsSign_eq]
  unfold gaugeTwoCocycle pairingRootFinset
  rw [Finset.filter_map, Finset.prod_map]
  refine Finset.prod_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
  change _ ↔ basePositive P b (P.root k) ∧ ¬ basePositive P b (ρX (q u)⁻¹ (P.root k)) ∧
    basePositive P b (ρX (q u * q v)⁻¹ (P.root k))
  rw [← hP.root_autHom_indexEquiv, ← hP.root_autHom_indexEquiv, basePositive_root_iff,
    basePositive_root_iff, basePositive_root_iff]

end ChiEmbeddingMultiplicative

open ChiEmbeddingMultiplicative ChiCochainCoboundary in
/-- **Multiplicativity of the χ-data embeddings** (Langlands–Shelstad §2.6, with Lemmas 2.1.A
and 2.5.A). -/
theorem chiEmbeddingMultiplicative : ChiEmbeddingMultiplicativeStatement.{u, v, w, x, y} := by
  intro W _ n grp ι _ X _ Y _ P _ b Γ _ ρX ρY q χ j x s₀ hP hs hl c hc u v
  obtain ⟨hχ, Λ, S, v₀, v₁, hch, hcw⟩ := hc
  have H : TwistData grp P b ρY hP.autHom q j x s₀ := by
    refine ⟨hs, hl, fun σ => rfl, fun w => ?_⟩
    obtain ⟨ω, m, hm, -⟩ := hcw w
    refine ⟨ω, fun t => ?_⟩
    obtain rfl := eq_tits hl hm.1
    have h1 := hm.2 t
    have h2 := tits_conj hl ω
      (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative))
    rw [← weylDual_mul, mul_inv_cancel, weylDual_one] at h2
    exact mul_left_cancel (mul_right_cancel (h1.trans h2.symm))
  set r := chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁
    with hr
  have hcw' : ∀ w, c w = j (r w) * (H.lift w * s₀ w) := by
    intro w
    obtain ⟨ω, m, hm, e⟩ := hcw w
    rw [e, (H.eq_of_isGaloisWeylTwist hm).2, mul_assoc]
  have hconj : ∀ w t, (H.lift w * s₀ w) * j t * (H.lift w * s₀ w)⁻¹ = j (dualAct q ρY w t) := by
    intro w t
    have e : (H.lift w * s₀ w) * j t * (H.lift w * s₀ w)⁻¹ =
        H.lift w * (s₀ w * j t * (s₀ w)⁻¹) * (H.lift w)⁻¹ := by
      group
    exact e.trans ((H.isGaloisWeylTwist w).2 t)
  have hcob : r u * dualAct q ρY u (r v) * (r (u * v))⁻¹ =
      gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P) (basePositive P b) (q u) (q v) :=
    chiCochainCoboundary_basePositive P q b hP hχ hch u v
  have ginv : (gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P) (basePositive P b)
      (q u) (q v))⁻¹ =
      gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P) (basePositive P b) (q u) (q v) := by
    rw [gaugeTwoCocycle_eq_sgnProd, sgnProd_inv]
  have key : r u * dualAct q ρY u (r v) *
      gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P) (basePositive P b) (q u) (q v) =
      r (u * v) :=
    @mul_eq_of_mul_inv_eq (Multiplicative Y →* ℂˣ) _ _ _ _ _ hcob ginv
  rw [hcw' (u * v), hcw' u, hcw' v]
  have e1 : j (r u) * (H.lift u * s₀ u) * (j (r v) * (H.lift v * s₀ v)) =
      j (r u) * ((H.lift u * s₀ u) * j (r v) * (H.lift u * s₀ u)⁻¹) *
        ((H.lift u * s₀ u) * (H.lift v * s₀ v)) := by
    group
  rw [e1, hconj, H.lift_mul_lift, titsSign_eq_gaugeTwoCocycle hP H, ← key, map_mul, map_mul]
  group
