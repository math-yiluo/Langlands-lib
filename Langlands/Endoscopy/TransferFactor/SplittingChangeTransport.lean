import Langlands.Endoscopy.TransferFactor.WeilSplittingChange
import Langlands.Endoscopy.Cover.CanonicalEmbeddingProof
import Langlands.Endoscopy.TransferFactor.GaugeSignCoboundary

/-! # Conjugators for a change of Γ-splittings from a transport of pinnings

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), (2.6.1),
(2.6.2), in the matrix model: if `(g, μ)` carries the pinning `(b, j, x)` to `(b', j', x')`, both
pinnings carry twist data (`DualTits.TwistData`) for the same section `s` and the same lift `δ` of
the Galois action, and `g` commutes with `s`, then `h = g n(μ) j(u)` and the gauge signs at
`δ(q w)` form a conjugator `IsSplittingChangeConjugator` between the two Γ-splittings.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Parameter Langlands.Endoscopy.Cover.CanonicalEmbedding

section Transport

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} [Fintype ι]
  [P.IsReduced] {Γ : Type*} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {δ : Γ →* P.Aut} {q : W →* Γ} {b b' : P.Base} {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x x' : ι → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}

/-! Commutative group identities in `T̂ = Hom(Y, ℂ^×)`, stated with the instances that the
statements below elaborate to (compare `ChiCochainCoboundary.T_mul_inv`). -/

omit [Fintype ι] [P.IsReduced] in
theorem T_mul_comm (a c : Multiplicative Y →* ℂˣ) : a * c = c * a := mul_comm a c

omit [Fintype ι] [P.IsReduced] in
theorem T_mul_assoc (a c d : Multiplicative Y →* ℂˣ) : a * c * d = a * (c * d) :=
  mul_assoc a c d

omit [Fintype ι] [P.IsReduced] in
theorem T_mul_left_comm (a c d : Multiplicative Y →* ℂˣ) : a * (c * d) = c * (a * d) :=
  mul_left_comm a c d

omit [Fintype ι] [P.IsReduced] in
theorem T_one_mul (a : Multiplicative Y →* ℂˣ) : 1 * a = a := one_mul a

variable (P) in
/-- The gauge `basePositive P b` at a root `P.root k` is positivity of `k` for the base `b`. -/
theorem basePositive_root_iff_isPos (b : P.Base) (k : ι) :
    basePositive P b (P.root k) ↔ b.IsPos k := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  rw [Langlands.Group.RootBase.isPos_iff_coroot_mem_closure b k]
  constructor
  · rintro ⟨γ, hγ, hc⟩
    rwa [P.root.injective hγ] at hc
  · exact fun h => ⟨k, rfl, h⟩

variable (P) in
/-- Exactly one of `k` and its negative is positive for a base. -/
theorem isPos_negIdx_iff (b : P.Base) (k : ι) : b.IsPos (negIdx P k) ↔ ¬ b.IsPos k := by
  rw [← basePositive_root_iff_isPos P, ← basePositive_root_iff_isPos P, root_negIdx]
  exact ChiCochainCoboundary.basePositive_neg_iff P b _
    ((ChiCochainCoboundary.mem_pairingRootFinset P).2 ⟨k, rfl⟩)

omit [Fintype ι] [P.IsReduced] in
/-- The lift `δ` of the Galois action acts on the roots as `ρX`. -/
theorem rho_root_eq_delta (hP : IsGaloisRootPairing ρX ρY P)
    (H : DualTits.TwistData grp P b ρY δ q j x s) (σ : Γ) (k : ι) :
    ρX σ⁻¹ (P.root k) = P.root ((δ σ)⁻¹.indexEquiv k) := by
  obtain ⟨i', hi', hc'⟩ := hP.root σ⁻¹ k
  rw [hi']
  congr 1
  apply P.coroot.injective
  rw [← hc', ← H.delta σ, RootPairing.Hom.coroot_coweightMap_apply]
  rfl

/-- The gauge signs of `twist_conj` are the gauge signs `s_{p/p'}` of LS §2.4 for the gauges
`p, p'` of the bases `b, b'`. -/
theorem gaugeSigns_eq_gaugeSign (hP : IsGaloisRootPairing ρX ρY P)
    (H : DualTits.TwistData grp P b ρY δ q j x s) {g : ComplexGL n} {μ : P.weylGroup}
    (htr : IsPinningTransport grp P b b' j j' x x' g μ) (σ : Γ) :
    gaugeSigns P b.IsPos (fun k => b.IsPos ((μ : P.Aut).indexEquiv k)) (δ σ) =
      gaugeSign ρX P.toLinearMap (pairingRootFinset P) (basePositive P b) (basePositive P b')
        σ := by
  classical
  have hb' : ∀ k, basePositive P b' (P.root k) ↔ b.IsPos ((μ : P.Aut).indexEquiv k) := fun k =>
    (basePositive_transport P (μ : P.Aut) b b' htr.2.1 k).trans
      (basePositive_root_iff_isPos P b _)
  unfold gaugeSigns signProd gaugeSign pairingRootFinset
  rw [Finset.filter_map, Finset.prod_map]
  refine Finset.prod_congr ?_ (fun k _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    rho_root_eq_delta hP H σ k, basePositive_root_iff_isPos, hb']

/-- `s_{p₁/p₂}(σ)² = 1`. -/
theorem gaugeSign_mul_self (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (R : Finset X) (p₁ p₂ : X → Prop)
    (σ : Γ) : gaugeSign ρX pair R p₁ p₂ σ * gaugeSign ρX pair R p₁ p₂ σ = 1 := by
  unfold gaugeSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun β _ => ChiCochainCoboundary.sign_mul_self pair β

/-- **Conjugators from a transport of pinnings** (LS (2.6.1), (2.6.2)). If `(g, μ)` carries the
pinning `(b, j, x)` to `(b', j', x')`, both carry twist data for the same section `s` and lift
`δ`, and `g` commutes with `s`, then `h = g n(μ) j(u)`, with `u` the product of `α(-1)` over the
roots made negative by `μ`, and the gauge signs `w ↦ s(δ(q w))` form a conjugator from the
Γ-splitting `(j, b, x, s)` to `(j', b', x', s)`. -/
theorem isSplittingChangeConjugator_of_twistData (hP : IsGaloisRootPairing ρX ρY P)
    (H : DualTits.TwistData grp P b ρY δ q j x s)
    (H' : DualTits.TwistData grp P b' ρY δ q j' x' s) {g : ComplexGL n} {μ : P.weylGroup}
    (htr : IsPinningTransport grp P b b' j j' x x' g μ) (hs : ∀ w, s w = g * s w * g⁻¹)
    (χ : X → W → ℂˣ) :
    IsSplittingChangeConjugator grp P b b' ρX ρY q χ j j' x x' s
      (g * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ))
      (fun w => gaugeSigns P b.IsPos (fun k => b.IsPos ((μ : P.Aut).indexEquiv k))
        (δ (q w))) := by
  refine ⟨?_, fun t => ?_, fun w ω m hm => ?_, fun Λ S v₀ v₁ hc => ?_⟩
  · have e : ((g * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ), (1 : W)) :
        ComplexGL n × W) =
        (g, 1) * (DualTits.tits H.lifts μ, 1) * (j (negSigns P b.IsPos μ), 1) := by
      ext <;> simp
    rw [e]
    exact grp.mul_mem (grp.mul_mem htr.1 (DualTits.tits_mem H.splitting.root_hom H.lifts μ))
      (H.splitting.torus_mem _)
  · have hc : j (negSigns P b.IsPos μ) * j t * (j (negSigns P b.IsPos μ))⁻¹ = j t := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm (negSigns P b.IsPos μ) t, mul_assoc,
        mul_inv_cancel, mul_one]
    calc g * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ) * j t *
          (g * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ))⁻¹ =
        g * (DualTits.tits H.lifts μ *
          (j (negSigns P b.IsPos μ) * j t * (j (negSigns P b.IsPos μ))⁻¹) *
            (DualTits.tits H.lifts μ)⁻¹) * g⁻¹ := by group
      _ = g * j (DualTits.weylDual P μ t) * g⁻¹ := by rw [hc, DualTits.tits_conj H.lifts μ t]
      _ = j' t := (htr.2.2.1 t).symm
  · obtain ⟨hω, hm'⟩ := H.eq_of_isGaloisWeylTwist hm
    subst hω hm'
    refine ⟨H'.omega w, H'.lift w, H'.isGaloisWeylTwist w, ?_⟩
    have key := twist_conj (isPos_negIdx_iff P b) H H' htr hs w 1
    simp only [map_one, one_mul] at key
    rw [DualTits.TwistData.lift, DualTits.TwistData.lift, ← mul_assoc (j' _)]
    refine key.symm.trans (congrArg (fun a => j' a * _ * s w) ?_)
    exact T_one_mul _
  · refine ⟨Λ, S, v₀, v₁, ChiCochainCoboundary.gaugeTriple P.toLinearMap (pairingRootFinset P)
      (basePositive P b) (basePositive P b') (choiceGauge q ρX Λ S), hc, fun w => ?_⟩
    have hR := ChiCochainCoboundary.weil_mem_pairingRootFinset P q hP
    have hneg := ChiCochainCoboundary.neg_mem_pairingRootFinset P
    have hb := ChiCochainCoboundary.basePositive_neg_iff P b
    have hb' := ChiCochainCoboundary.basePositive_neg_iff P b'
    have hne : ∀ α ∈ pairingRootFinset P, -α ≠ α := fun α hα h => by
      have h' := hb α hα
      rw [h] at h'
      exact iff_not_self h'
    have hp₀ := ChiCochainCoboundary.choiceGauge_neg hc hne
    have E := ChiCochainCoboundary.gaugeSign_mul_mul q ρX ρY P.toLinearMap hP.pairing
      (pairingRootFinset P) hR hneg (basePositive P b) (basePositive P b')
      (choiceGauge q ρX Λ S) hb hb' hp₀ w
    dsimp only
    rw [gaugeSigns_eq_gaugeSign hP H htr (q w)]
    unfold chiCochain
    rw [← E]
    have hA := gaugeSign_mul_self (ρX := ρX) P.toLinearMap (pairingRootFinset P) (basePositive P b)
      (choiceGauge q ρX Λ S) (q w)
    have hB := gaugeSign_mul_self (ρX := ρX) P.toLinearMap (pairingRootFinset P) (basePositive P b)
      (basePositive P b') (q w)
    set A := gaugeSign ρX P.toLinearMap (pairingRootFinset P) (basePositive P b)
      (choiceGauge q ρX Λ S) (q w)
    set B := gaugeSign ρX P.toLinearMap (pairingRootFinset P) (basePositive P b)
      (basePositive P b') (q w)
    set C := gaugeSign ρX P.toLinearMap (pairingRootFinset P) (basePositive P b')
      (choiceGauge q ρX Λ S) (q w)
    set O := ∏ α ∈ Λ, orbitCochain q ρX P.toLinearMap χ α (S α) (v₀ α) (v₁ α) w
    calc A * O * B * (B * A * C) = (A * A) * (B * B) * (C * O) := by
          simp only [T_mul_comm, T_mul_left_comm, T_mul_assoc]
      _ = C * O := by rw [hA, hB, T_one_mul, T_one_mul]

end Transport

end Langlands.Endoscopy.TransferFactor
