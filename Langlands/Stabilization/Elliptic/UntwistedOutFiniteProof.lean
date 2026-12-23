import Langlands.Stabilization.Elliptic.UntwistedOutFinite
import Langlands.Stabilization.Elliptic.OutFiniteTorus
import Langlands.Group.Mostow.SelfAdjoint
import Langlands.Endoscopy.Data.OutProof

/-! # Proof of the finiteness of the outer automorphisms of an untwisted endoscopic datum -/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.OutKernel
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

universe u

/-- Commutation with a conjugate `c s c⁻¹` is commutation of the conjugate `c⁻¹ h c` with
`s`. -/
theorem conj_comm_iff {G : Type*} [Group G] (c s h : G) :
    h * (c * s * c⁻¹) = c * s * c⁻¹ * h ↔ s * (c⁻¹ * h * c) = c⁻¹ * h * c * s := by
  constructor
  · intro e
    calc s * (c⁻¹ * h * c) = c⁻¹ * (c * s * c⁻¹ * h) * c := by group
      _ = c⁻¹ * (h * (c * s * c⁻¹)) * c := by rw [e]
      _ = c⁻¹ * h * c * s := by group
  · intro e
    calc h * (c * s * c⁻¹) = c * (c⁻¹ * h * c * s) * c⁻¹ := by group
      _ = c * (s * (c⁻¹ * h * c)) * c⁻¹ := by rw [e]
      _ = c * s * c⁻¹ * h := by group

/-- A matrix commutes with `c y c⁻¹` exactly when its conjugate by `c⁻¹` commutes with `y`. -/
theorem commute_conj_iff {n : ℕ} (c y : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Commute X ((c * y * c⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ↔
      Commute (conjLin c⁻¹ X) (y : Matrix (Fin n) (Fin n) ℂ) := by
  rw [conjLin_apply, inv_inv]
  simp only [Commute, SemiconjBy, Units.val_mul]
  constructor
  · intro h
    calc (↑c⁻¹ * X * ↑c) * (y : Matrix (Fin n) (Fin n) ℂ) =
          ↑c⁻¹ * (X * (↑c * ↑y * ↑c⁻¹)) * ↑c := by simp [mul_assoc]
      _ = ↑c⁻¹ * ((↑c * ↑y * ↑c⁻¹) * X) * ↑c := by rw [h]
      _ = ↑y * (↑c⁻¹ * X * ↑c) := by simp [mul_assoc]
  · intro h
    calc X * (↑c * ↑y * ↑c⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
          ↑c * ((↑c⁻¹ * X * ↑c) * ↑y) * ↑c⁻¹ := by simp [mul_assoc]
      _ = ↑c * (↑y * (↑c⁻¹ * X * ↑c)) * ↑c⁻¹ := by rw [h]
      _ = ↑c * ↑y * ↑c⁻¹ * X := by simp [mul_assoc]

/-- Zariski closedness is preserved by conjugation: if `H` is Zariski closed, so is
`{g | x⁻¹ g x ∈ H}`. The entries of `x⁻¹ g x` are linear in those of `g`. -/
theorem eval_bind₁_conj {n : ℕ} (x g : GL (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    MvPolynomial.eval (fun ij => g.val ij.1 ij.2) (MvPolynomial.bind₁ (fun ij : Fin n × Fin n =>
      ∑ l, ∑ k, MvPolynomial.C (x⁻¹.val ij.1 k * x.val l ij.2) * MvPolynomial.X (k, l)) p) =
    MvPolynomial.eval (fun ij => (x⁻¹ * g * x).val ij.1 ij.2) p := by
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _ = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval _ p = MvPolynomial.eval _ p
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun ij => ?_)
  simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.id_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Elements of `Aut(G')` normalize the centralizer of `s̃` in `Ĝ`: conjugation by them
preserves commutation with `s̃`, since `x s̃ x⁻¹ = z s̃` with `z` central. -/
theorem commute_conj_iff_of_mem_aut {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    {x : ComplexGL L.n} (hx : x ∈ D.aut) {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    D.s * g = g * D.s ↔ D.s * (x * g * x⁻¹) = x * g * x⁻¹ * D.s := by
  obtain ⟨hxL, -, z, hz, hzs⟩ := hx
  have hk : x * g * x⁻¹ ∈ L.dual := L.dual.mul_mem (L.dual.mul_mem hxL hg) (L.dual.inv_mem hxL)
  have hzk : x * g * x⁻¹ * z = z * (x * g * x⁻¹) := Subgroup.mem_centralizer_iff.mp hz.2 _ hk
  have e1 : x * (D.s * g) * x⁻¹ = z * (D.s * (x * g * x⁻¹)) := by
    calc x * (D.s * g) * x⁻¹ = (x * D.s * x⁻¹) * (x * g * x⁻¹) := by group
      _ = z * (D.s * (x * g * x⁻¹)) := by rw [hzs, mul_assoc]
  have e2 : x * (g * D.s) * x⁻¹ = z * (x * g * x⁻¹ * D.s) := by
    calc x * (g * D.s) * x⁻¹ = (x * g * x⁻¹) * (x * D.s * x⁻¹) := by group
      _ = (x * g * x⁻¹ * z) * D.s := by rw [hzs]; simp only [mul_assoc]
      _ = z * (x * g * x⁻¹ * D.s) := by rw [hzk, mul_assoc]
  rw [← (MulAut.conj x).injective.eq_iff, MulAut.conj_apply, MulAut.conj_apply, e1, e2,
    mul_right_inj]

/-- **Finiteness of `Out(G')`** for a datum whose twist is trivial. -/
theorem outFinite_of_twist_eq_one {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} (hL : L.twist = 1) {a : W → ComplexGL L.n}
    (D : EndoscopicDatum L a) (hAlg : L.Algebraic)
    (hunip : ∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    Finite D.Out ∧ Nat.card D.Out ≤ L.n ^ L.n := by
  -- The dual group `H = Ĝ`.
  have hHc : IsClosed (L.dual : Set (ComplexGL L.n)) := StandardOutKernel.isClosed_dual hAlg
  have hHP : IsPolynomiallyDefined L.dual := isPolynomiallyDefined_dual hAlg
  have hHconn : IsConnected (L.dual : Set (ComplexGL L.n)) := L.connected
  have hHi : ∀ X ∈ lieSubmodule L.dual hHc, Complex.I • X ∈ lieSubmodule L.dual hHc :=
    fun X hX => smul_I_mem_lieSubmodule L.dual hHP hHc X hX
  have hsH : D.s ∈ L.dual := by
    have h : D.s * L.twist⁻¹ ∈ L.dual := D.s_mem
    rwa [hL, inv_one, mul_one] at h
  have hsG : ∀ g ∈ L.dual, D.s * g * D.s⁻¹ ∈ L.dual := fun g hg =>
    L.dual.mul_mem (L.dual.mul_mem hsH hg) (L.dual.inv_mem hsH)
  -- Step A: a finite-order replacement `d₀` of `s̃` with the same commutant, normalizing `Ĝ`.
  obtain ⟨d₀, m, hm, hdm, ⟨N, a', hd₀⟩, hcomm₀⟩ := exists_finiteOrder_replacement D.semisimple
  have hsL : ∀ X ∈ lieSubmodule L.dual hHc, conjLin D.s X ∈ lieSubmodule L.dual hHc :=
    fun X hX => conjLin_mem_lieSubmodule hHc hsG hX
  have hd₀L : ∀ X ∈ lieSubmodule L.dual hHc, conjLin d₀ X ∈ lieSubmodule L.dual hHc :=
    fun X hX => conjLin_mem_of_sum hHi hsL hd₀ hX
  have hd₀G : ∀ g ∈ L.dual, d₀ * g * d₀⁻¹ ∈ L.dual := fun g hg =>
    conj_mem_of_conjLin_mem hHc hHconn hd₀L hg
  have hsum : ∀ X : Matrix (Fin L.n) (Fin L.n) ℂ,
      Commute X (D.s : Matrix (Fin L.n) (Fin L.n) ℂ) →
        conjLin d₀ X = (∑ k ∈ Finset.range N, a' k) • X := by
    intro X hX
    rw [hd₀, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [OutFiniteTorus.conjLin_eq_of_commute' (by rw [Units.val_pow_eq_pow_val]; exact hX.pow_right k)]
  have h1 := hsum 1 (Commute.one_left _)
  rw [conjLin_apply, mul_one, Units.mul_inv] at h1
  have hcomm : ∀ X : Matrix (Fin L.n) (Fin L.n) ℂ,
      Commute X (d₀ : Matrix (Fin L.n) (Fin L.n) ℂ) ↔
        Commute X (D.s : Matrix (Fin L.n) (Fin L.n) ℂ) := by
    intro X
    refine ⟨hcomm₀ X, fun hX => OutFiniteTorus.commute_of_conjLin_eq ?_⟩
    calc conjLin d₀ X = (∑ k ∈ Finset.range N, a' k) • X := hsum X hX
      _ = ((∑ k ∈ Finset.range N, a' k) • (1 : Matrix (Fin L.n) (Fin L.n) ℂ)) * X := by
        rw [smul_mul_assoc, one_mul]
      _ = X := by rw [← h1, one_mul]
  -- Step B: Mostow's theorem gives a conjugate `G₁ = x₀ Ĝ x₀⁻¹` stable under conjugate
  -- transpose; it is the dual group of a matrix L-group `L₁`.
  obtain ⟨x₀, hx₀⟩ := Langlands.Group.Mostow.exists_conj_star_mem L.dual hHP hHconn hunip
  let G₀ : Subgroup (ComplexGL L.n) := L.dual.comap (MulAut.conj x₀⁻¹).toMonoidHom
  have hmem₀ : ∀ g, g ∈ G₀ ↔ x₀⁻¹ * g * x₀ ∈ L.dual := fun g => by
    simp only [G₀, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  let L₁ : MatrixLGroup W :=
    { n := L.n
      group := G₀.prod ⊤
      connected := by
        have e : (fun g => (g, (1 : W))) ⁻¹' ((G₀.prod ⊤ : Subgroup (ComplexGL L.n × W)) :
            Set (ComplexGL L.n × W)) = (fun g => x₀ * g * x₀⁻¹) '' (L.dual : Set (ComplexGL L.n)) := by
          ext g
          simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_prod, Subgroup.mem_top,
            and_true, Set.mem_image, hmem₀]
          constructor
          · intro h
            exact ⟨_, h, by group⟩
          · rintro ⟨y, hy, rfl⟩
            have e : x₀⁻¹ * (x₀ * y * x₀⁻¹) * x₀ = y := by group
            rw [e]
            exact hy
        rw [e]
        exact hHconn.image _ ((continuous_const.mul continuous_id).mul continuous_const).continuousOn }
  have hmem1 : ∀ g, g ∈ L₁.dual ↔ x₀⁻¹ * g * x₀ ∈ L.dual := fun g => by
    rw [← hmem₀]
    exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_top _⟩⟩
  have hGs₁ : ∀ g ∈ L₁.dual, star g ∈ L₁.dual := fun g hg =>
    (hmem1 _).2 (hx₀ g ((hmem1 g).1 hg))
  have hAlg₁ : L₁.Algebraic := by
    intro x hx
    rw [hmem1]
    apply hAlg
    intro p hp
    have h := hx _ (fun y hy => by rw [eval_bind₁_conj]; exact hp _ ((hmem1 y).1 hy))
    rwa [eval_bind₁_conj] at h
  have hL₁ : L₁.IsReductiveModel := ⟨hAlg₁, fun g hg => ⟨star g, hGs₁ g hg,
    by rw [Units.coe_star, Matrix.star_eq_conjTranspose]⟩⟩
  have hGc₁ : IsClosed (L₁.dual : Set (ComplexGL L.n)) := StandardOutKernel.isClosed_dual hAlg₁
  have hGP₁ : IsPolynomiallyDefined L₁.dual := isPolynomiallyDefined_dual hAlg₁
  have hG₁conn : IsConnected (L₁.dual : Set (ComplexGL L.n)) := L₁.connected
  have hGi₁ : ∀ X ∈ lieSubmodule L₁.dual hGc₁, Complex.I • X ∈ lieSubmodule L₁.dual hGc₁ :=
    fun X hX => smul_I_mem_lieSubmodule L₁.dual hGP₁ hGc₁ X hX
  have hKconn₁ : IsConnected ((L₁.dual ⊓ unitaryUnits L.n : Subgroup (ComplexGL L.n)) :
      Set (ComplexGL L.n)) := by
    have h := isConnected_dual_unitary L₁ hL₁
    have e : ((L₁.dual ⊓ unitaryUnits L.n : Subgroup (ComplexGL L.n)) : Set (ComplexGL L.n)) =
        {g | g ∈ L₁.dual ∧ (g : Matrix (Fin L.n) (Fin L.n) ℂ) ∈
          Matrix.unitaryGroup (Fin L.n) ℂ} := by
      ext g
      rw [SetLike.mem_coe, Subgroup.mem_inf, mem_unitaryUnits]
      rfl
    rw [e]
    exact h
  -- Step C: conjugate `d₁ = x₀ d₀ x₀⁻¹` into the unitary group by `b` normalizing `G₁`.
  set d₁ := x₀ * d₀ * x₀⁻¹ with hd₁_def
  have hd₁G : ∀ g ∈ L₁.dual, d₁ * g * d₁⁻¹ ∈ L₁.dual := by
    intro g hg
    rw [hmem1] at hg ⊢
    have e : x₀⁻¹ * (d₁ * g * d₁⁻¹) * x₀ = d₀ * (x₀⁻¹ * g * x₀) * d₀⁻¹ := by
      simp only [hd₁_def]
      group
    rw [e]
    exact hd₀G _ hg
  have hdm₁ : d₁ ^ m = 1 := by rw [hd₁_def, conj_pow, hdm, mul_one, mul_inv_cancel]
  obtain ⟨b, hbG, hbG', hbu⟩ := exists_normalizer_conj_unitary L₁.dual hGc₁ hGP₁ hGs₁ hm hdm₁ hd₁G
  set c := b⁻¹ * x₀ with hc_def
  have hmemc : ∀ g, g ∈ L₁.dual ↔ c⁻¹ * g * c ∈ L.dual := by
    intro g
    have e : c⁻¹ * g * c = x₀⁻¹ * (b * g * b⁻¹) * x₀ := by simp only [hc_def]; group
    rw [e, ← hmem1]
    constructor
    · exact hbG g
    · intro h
      have h2 := hbG' _ h
      have e2 : b⁻¹ * (b * g * b⁻¹) * b = g := by group
      rwa [e2] at h2
  set d := b⁻¹ * d₁ * b with hd_def
  have hdc : d = c * d₀ * c⁻¹ := by simp only [hd_def, hd₁_def, hc_def]; group
  have hdm' : d ^ m = 1 := by
    have e : d = b⁻¹ * d₁ * b⁻¹⁻¹ := by rw [inv_inv]
    rw [e, conj_pow, hdm₁, mul_one, mul_inv_cancel]
  have hdG : ∀ g ∈ L₁.dual, d * g * d⁻¹ ∈ L₁.dual := by
    intro g hg
    have e : d * g * d⁻¹ = b⁻¹ * (d₁ * (b * g * b⁻¹) * d₁⁻¹) * b := by
      simp only [hd_def]
      group
    rw [e]
    exact hbG' _ (hd₁G _ (hbG _ hg))
  set s₂ := c * D.s * c⁻¹ with hs₂_def
  have hs₂ : s₂ ∈ L₁.dual := by
    rw [hmemc]
    have e : c⁻¹ * s₂ * c = D.s := by simp only [hs₂_def]; group
    rw [e]
    exact hsH
  have hcomm₂ : ∀ X : Matrix (Fin L.n) (Fin L.n) ℂ,
      Commute X (s₂ : Matrix (Fin L.n) (Fin L.n) ℂ) ↔
        Commute X (d : Matrix (Fin L.n) (Fin L.n) ℂ) := by
    intro X
    rw [hs₂_def, hdc, commute_conj_iff, commute_conj_iff, hcomm]
  -- The setting of the matrix core.
  let S : OutFiniteTorus.Setting L.n :=
    { G := L₁.dual
      poly := hGP₁
      closed := hGc₁
      conn := hG₁conn
      star_mem := hGs₁
      unitary_conn := hKconn₁
      smul_I := hGi₁
      d := d
      d_unitary := mem_unitaryUnits.2 hbu
      m := m
      m_pos := hm
      d_pow := hdm'
      d_conj := hdG
      s := s₂
      s_mem := hs₂
      commute_s_iff := hcomm₂ }
  have hZc : ∀ h, h ∈ S.Z ↔ (c⁻¹ * h * c ∈ L.dual ∧ D.s * (c⁻¹ * h * c) = c⁻¹ * h * c * D.s) := by
    intro h
    rw [S.mem_Z]
    exact and_congr (hmemc h) (conj_comm_iff c D.s h)
  obtain ⟨Φ, hΦ⟩ := S.exists_separating_map
  have hG : ∀ x ∈ D.aut, c * x * c⁻¹ ∈ S.G := by
    intro x hx
    show c * x * c⁻¹ ∈ L₁.dual
    rw [hmemc]
    have e : c⁻¹ * (c * x * c⁻¹) * c = x := by group
    rw [e]
    exact hx.1
  have hN : ∀ x ∈ D.aut, c * x * c⁻¹ ∈ Subgroup.normalizer (S.Z : Set (ComplexGL L.n)) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [hZc, hZc]
    have e : c⁻¹ * (c * x * c⁻¹ * h * (c * x * c⁻¹)⁻¹) * c = x * (c⁻¹ * h * c) * x⁻¹ := by group
    rw [e]
    constructor
    · rintro ⟨hk, hks⟩
      exact ⟨L.dual.mul_mem (L.dual.mul_mem hx.1 hk) (L.dual.inv_mem hx.1),
        (commute_conj_iff_of_mem_aut hx hk).1 hks⟩
    · rintro ⟨hk, hks⟩
      have hk' : c⁻¹ * h * c ∈ L.dual := by
        have h2 := L.dual.mul_mem (L.dual.mul_mem (L.dual.inv_mem hx.1) hk) hx.1
        have e2 : x⁻¹ * (x * (c⁻¹ * h * c) * x⁻¹) * x = c⁻¹ * h * c := by group
        rwa [e2] at h2
      exact ⟨hk', (commute_conj_iff_of_mem_aut hx hk').2 hks⟩
  -- Transport of the identity component.
  have hdual : ∀ w : ComplexGL L.n, c * w * c⁻¹ ∈ S.G' → w ∈ D.dual := by
    intro w hw
    rw [D.mem_dual_iff]
    have hT : IsPreconnected ((fun g => c⁻¹ * g * c) '' (S.G' : Set (ComplexGL L.n))) :=
      (isConnected_identityComponent S.Z).isPreconnected.image _
        ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
    have h1T : (1 : ComplexGL L.n) ∈ (fun g => c⁻¹ * g * c) '' (S.G' : Set (ComplexGL L.n)) :=
      ⟨1, S.G'.one_mem, by group⟩
    have hsub : (fun g => c⁻¹ * g * c) '' (S.G' : Set (ComplexGL L.n)) ⊆
        {g | g ∈ L.dual ∧ D.s * g = g * D.s} := by
      rintro _ ⟨g, hg, rfl⟩
      exact (hZc g).1 (S.G'_le_Z hg)
    have hwT : w ∈ (fun g => c⁻¹ * g * c) '' (S.G' : Set (ComplexGL L.n)) :=
      ⟨c * w * c⁻¹, hw, by group⟩
    exact hT.subset_connectedComponentIn h1T hsub hwT
  have hsep : ∀ x y : ComplexGL L.n, x ∈ D.aut → y ∈ D.aut →
      Φ (c * x * c⁻¹) = Φ (c * y * c⁻¹) → x⁻¹ * y ∈ D.dual := by
    intro x y hx hy hxy
    apply hdual
    have h := hΦ _ _ (hG x hx) (hN x hx) (hG y hy) (hN y hy) hxy
    have e : c * (x⁻¹ * y) * c⁻¹ = (c * x * c⁻¹)⁻¹ * (c * y * c⁻¹) := by group
    rw [e]
    exact h
  -- Counting.
  let f : D.Out → (Fin L.n → Fin L.n) := fun q => Φ (c * (q.out : ComplexGL L.n) * c⁻¹)
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq,
      Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact D.dual_le_outKernel (hsep _ _ q₁.out.2 q₂.out.2 h)
  refine ⟨Finite.of_injective f hf, ?_⟩
  calc Nat.card D.Out ≤ Nat.card (Fin L.n → Fin L.n) := Nat.card_le_card_of_injective f hf
    _ = L.n ^ L.n := by rw [Nat.card_fun, Nat.card_fin]

/-- **Finiteness of `Out(G')`.** -/
theorem untwistedOutFinite : UntwistedOutFiniteStatement :=
  fun D hAlg hunip => outFinite_of_twist_eq_one rfl D hAlg hunip

end Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof
