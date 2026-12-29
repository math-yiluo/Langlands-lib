import Langlands.Endoscopy.Tempered.MixedLeviActionStatement
import Langlands.Endoscopy.Tempered.OuterPairingProof
import Langlands.Endoscopy.CoTempered.PairedComponents
import Langlands.Endoscopy.CoTempered.PairedScalars
import Langlands.Endoscopy.ECR.ParabolicDescentProof
import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable MeasureTheory HarmonicAnalysis BaseChange
open Whittaker CoTempered.PairedExtension Induction.BinaryTensor
open scoped Classical TensorProduct
universe u v w i g r o a

namespace MixedLevi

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
private theorem fixedGL (hi : π.IsIrreducible) (hr : ρ.IsIrreducible) :
    Nonempty (Extension θ π) := by
  let σ : Representation ℂ G V := π.comp θ.toMonoidHom
  let : σ.IsIrreducible := Induction.isIrreducible_comp_of_surjective π θ.toMonoidHom θ.surjective hi
  let : Nontrivial Z := CharacterSeparation.nontrivial_of_isIrreducible hr
  let idZ := Representation.trivial ℂ G Z
  suffices Nonempty ((π.tprod idZ).Equiv (σ.tprod idZ)) from
    this.elim (TensorMultiplicity.nonempty_equiv_of_tensor_trivial π σ)
  refine ⟨Representation.Equiv.mk E.toLinearEquiv fun x => ?_⟩
  have h := transport π ρ τ θ ε hτ E (x, 1)
  simpa [external, Representation.tprod_apply, σ, idZ, Representation.trivial] using h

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
  exact MixedLevi.compare (p.glModel L) ((B.group p.residual).model c.val).representation
    w.act.toMulEquiv θ.toMulEquiv ε hl (T c).extension (p.inducing_admissible L c)
    (simple p L c) U

include hz in
set_option maxHeartbeats 1600000 in
private theorem covariance (s : A (B.P p.residual).I) (hc : Compatible T s ε)
    (he : B.C.kind (B.P p.residual).group = .evenO) :
    B.S.ComponentTests (B.P p.residual).group ∧
    ∃ (t : B.S.DetTwist (B.P p.residual).group) (a : t.PacketAction (B.packet p.residual)), ∀ j,
      z ((B.packet p.residual).toSupport (a.perm j)) =
        parityCharacter ((B.P p.residual).family.det s) * z ((B.packet p.residual).toSupport j) := by
  obtain ⟨tests, det, t, a, h⟩ := hc he
  refine ⟨tests, t, a, fun j => ?_⟩
  let c := (B.packet p.residual).toSupport j
  let d := (B.packet p.residual).toSupport (a.perm j)
  obtain ⟨e, heq, hcomm⟩ := h j
  let ρ := ((B.group p.residual).model d.val).representation
  let D : (B.group p.residual).model d.val ≃ₗ[ℂ] (B.group p.residual).model d.val :=
    { toLinearMap := ρ ε
      invFun := ρ ε⁻¹
      left_inv := ρ.inv_self_apply ε
      right_inv := ρ.self_inv_apply ε }
  let F := TensorProduct.congr U.toLinearEquiv (e.trans D)
  let χ := parityCharacter ((B.P p.residual).family.det s)
  have hall (v) : z d • F v = (χ * z c) • F v := by
    induction v using TensorProduct.inductionOn with
    | add v u hv hu => rw [map_add, smul_add, hv, hu, smul_add]
    | tmul v u =>
      have hj := hcomm (v ⊗ₜ[ℂ] u)
      change TensorProduct.map LinearMap.id e.toLinearMap
        ((T c).extension.toLinearMap (v ⊗ₜ[ℂ] u)) =
          (T d).extension.toLinearMap (TensorProduct.map LinearMap.id e.toLinearMap (v ⊗ₜ[ℂ] u)) at hj
      rw [hz, hz] at hj
      simp only [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, heq, det, TensorProduct.tmul_smul, smul_smul] at hj
      rw [mul_comm χ]
      exact hj.symm
  have := CharacterSeparation.nontrivial_of_isIrreducible (simple p L c)
  obtain ⟨v, hv⟩ := exists_ne (0 : space p L ⊗[ℂ] (B.group p.residual).model c.val)
  exact smul_left_injective ℂ (show F v ≠ 0 from fun h0 =>
    hv (F.injective (h0.trans (map_zero F).symm))) (hall v)

variable [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]

include hz in
set_option maxHeartbeats 1600000 in
private theorem product (f : SchwartzBruhat (p.GLProduct L))
    (h : SchwartzBruhat (B.group p.residual).X) :
    trace T ε f h = twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
      U.toLinearMap f * ((↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
        ∑ j, B.sign p.residual j (B.P p.residual).sArthur *
          (z ((B.packet p.residual).toSupport j) *
            (B.group p.residual).theta ((B.packet p.residual).label j) h)) := by
  unfold trace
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

include hz in
set_option maxHeartbeats 5800000 in
private theorem identify {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    (s : A (B.P p.residual).I) (he : D.ECR2 p.residual) (hc : Compatible T s ε)
    (f : SchwartzBruhat (p.GLProduct L))
    (hf : twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
      U.toLinearMap f ≠ 0)
    (hm : ∀ h, B.S.Support (B.P p.residual) s h →
      ∃ (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
        ECR.Parabolic.MatchesSum (D.E p.residual s) h k ∧
        (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet p.residual) (D.E p.residual s) n) ∧
        trace T ε f h = twistedDistribution (blocks p L).haar (p.glModel L)
          (p.glModel_admissible L) U.toLinearMap f * ∑ j, (D.E p.residual s).value (k j)) :
    ∀ h, (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
      ∑ j, B.sign p.residual j (B.P p.residual).sArthur *
        (z ((B.packet p.residual).toSupport j) *
          (B.group p.residual).theta ((B.packet p.residual).label j) h) =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s h := by
  have cov := covariance (p := p) (L := L) (w := w) (θ := θ) T U ε z hz s hc
  refine full_character (B := B) (x := p.residual) s z cov ?_
  intro h hh
  obtain ⟨n,k,matchSum,hSum,hprod⟩ := hm h hh
  have rel : ECR.Parabolic.TensorRelation (B.packet p.residual) (D.E p.residual s) n := by
    by_cases h1 : n = 1
    · rw [ECR.Parabolic.TensorRelation, ite_eq_left h1]
      exact he s
    exact hSum h1
  have e := product (p := p) (L := L) (w := w) (θ := θ) T U ε z hz f h
  rw [rel.apply hh matchSum] at hprod
  exact mul_left_cancel₀ hf (e.symm.trans hprod)

private theorem residual {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    (ht : x.G.Tempered x.ψ) (ha : (B.P x).sArthur = 0) (he : D.ECR2 x)
    {s : A (B.P x).I} {ε : (B.group x).X}
    {H : Subgroup (B.group x).X} {ξ : H →* ℂˣ} (hg : SignedResidualGeneric B x D s ε H ξ)
    (k : (B.packet x).Occ) (ℓ : functionals H ξ (packetRep B x k)) :
    ℓ.val.comp (B.sign x k s • packetRep B x k ε) = ℓ.val := by
  rcases hg with ⟨rfl, hs, hgen⟩ | ⟨ho,hp,hs,hε,h2,hd,hgen⟩
  · by_cases h : ℓ = 0
    · rw [h]
      exact LinearMap.zero_comp _
    rw [hgen k ⟨ℓ,0,h⟩ s hs, one_smul, map_one]
    rfl
  exact outerPairing B x D s ε H ξ ho ht hp ha hs hε h2 he hd hgen k ℓ

private theorem slice {G H : Type*} [Group G] [Group H] {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ G V) (ρ : Representation ℂ H Z)
    (U : Module.End ℂ V) (q : ℂ) (ε : H)
    (M : Subgroup H) (ξ : M →* ℂˣ) (N : Subgroup (G × H)) (χ : N →* ℂˣ)
    (hM : ∀ h : M, ∃ a : N, a.val = (1,h.val) ∧ χ a = ξ h)
    (hl : ∀ ℓ : Module.Dual ℂ V,
      (∀ a : N, a.val.2 = 1 → ∀ v, ℓ (π a.val.1 v) = (χ a : ℂ) * ℓ v) → ℓ.comp U = ℓ)
    (hr : ∀ ℓ : functionals M ξ ρ, ℓ.val.comp (q • ρ ε) = ℓ.val)
    (Ω : functionals N χ (external π ρ)) :
    Ω.val.comp (q • TensorProduct.map U (ρ ε)) = Ω.val := by
  let left (y : Z) := Ω.val.comp ((TensorProduct.mk ℂ V Z).flip y)
  have hleft (y : Z) : (left y).comp U = left y := by
    apply hl
    intro a ha v
    have eq := Ω.property a (v ⊗ₜ[ℂ] y)
    rw [external_tmul, ha, map_one, Module.End.one_apply] at eq
    exact eq
  let right (v : V) := Ω.val.comp (TensorProduct.mk ℂ V Z v)
  have hright (v : V) : right v ∈ functionals M ξ ρ := by
    intro h y
    obtain ⟨m, hm, hm'⟩ := hM h
    have eq := Ω.property m (v ⊗ₜ[ℂ] y)
    rw [hm, hm', external_tmul, map_one, Module.End.one_apply] at eq
    exact eq
  apply TensorProduct.ext'
  intro v y
  have e₁ : Ω.val (U v ⊗ₜ[ℂ] ρ ε y) = Ω.val (v ⊗ₜ[ℂ] ρ ε y) :=
    LinearMap.congr_fun (hleft (ρ ε y)) v
  have e₂ : Ω.val (v ⊗ₜ[ℂ] (q • ρ ε y)) = Ω.val (v ⊗ₜ[ℂ] y) :=
    LinearMap.congr_fun (hr ⟨right v, hright v⟩) y
  rw [TensorProduct.tmul_smul, map_smul] at e₂
  rw [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul, map_smul, e₁, e₂]

end MixedLevi

open MixedLevi

set_option maxHeartbeats 8500000 in
theorem mixedLeviAction : MixedLeviActionStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x p L _ _ P w T θ ε hl y
  refine ⟨p.smaller, p.gl_smaller, ?_, ?_⟩
  · rintro ⟨k⟩
    let c := (B.packet y).toSupport k
    exact fixedGL (p.glModel L) ((B.group y).model c.val).representation w.act.toMulEquiv
      θ.toMulEquiv ε hl (T c).extension (glSimple p L) c.val.val.exists_eq.choose_spec.1
  intro U s ht ha ecr hc Φ htest
  have he := ecr y rfl p.smaller ht
  obtain ⟨z, hz⟩ := scalars (p := p) (L := L) (w := w) (θ := θ) T U ε hl
  obtain ⟨f₀, hf, hm⟩ := htest
  have hall := identify (p := p) (L := L) (w := w) (θ := θ) (D := D) T U ε z hz s he hc f₀ hf hm
  constructor
  · intro f h
    have e := MixedLevi.product (p := p) (L := L) (w := w) (θ := θ) T U ε z hz f h
    exact e.trans (congrArg (Φ f * ·) (hall h))
  intro k c hk Q
  have hq : (T c).extension.toLinearMap = Q := by
    have eq := recover (B := B) (x := y) s z hall c (fibreWeight ha k) (B.sign y k s) hk
    exact (hz c).trans (congrArg (fun b : ℂ => b • TensorProduct.map U.toLinearMap
      (((B.group p.residual).model c.val).representation ε)) eq)
  refine ⟨hq, fun f g => LinearMap.congr_fun hq (((T c).normalized f).1.1 g), ?_⟩
  intro H ξ hg N χ hN hU Ω
  rw [hq]
  exact slice (p.glModel L) ((B.group y).model c.val).representation U.toLinearMap
    (B.sign y k s) ε H ξ N χ hN hU (residual ht ha he hg k) Ω

end Langlands.Endoscopy.Tempered
