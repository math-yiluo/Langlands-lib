import Langlands.Stabilization.Spectral.RankOne
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Torsor

/-! # Normalizers and the proper torus coefficient in split rank one -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral.RankOne

open NumberField IsDedekindDomain Langlands.Global Langlands.Shimura.KottwitzDual
open Langlands.GroupScheme.GeneralLinear Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {k : Type} [Field k] [NumberField k]

local notation "ρ" => AdelicGL.rational k 2
local notation "J" => signedAntidiagonalUnit 2 k
set_option quotPrecheck false in
local notation "D" => diagonalTorusUnits.{0} (Fin 2) k

private theorem pinned_rational (g : RationalGL k 2) :
    pinned k (ρ g) = ρ (Endoscopy.glTwist (1 : k ≃ₐ[k] k) 2 (one_mul _) g) := by
  rw [Endoscopy.glTwist_one, twist_apply, map_mul, map_mul, map_inv]
  change ρ J * GeneralLinear.inverseTranspose _ _ (ρ g) * (ρ J)⁻¹ = _
  rw [Automorphic.inverseTranspose_rational]
  rfl

omit [NumberField k] in
private theorem reflection_diag (t : ULift.{0} (Fin 2) → kˣ) :
    J * D t * J⁻¹ = D (fun i => t ⟨i.down.rev⟩) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_diagonalTorusUnits, coe_diagonalTorusUnits]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change signedAntidiagonal 2 k i j * _ = _ * signedAntidiagonal 2 k i j
  by_cases h : j = i.rev
  · subst j
    exact mul_comm _ _
  · simp [signedAntidiagonal, h]

omit [NumberField k] in
private theorem twist_diag (t : ULift.{0} (Fin 2) → kˣ) :
    Endoscopy.glTwist (1 : k ≃ₐ[k] k) 2 (one_mul _) (D t) =
      D (fun i => (t ⟨i.down.rev⟩)⁻¹) := by
  have ht : transposeInv 2 k (D t) = D t⁻¹ := by
    apply Units.ext
    change ((D t)⁻¹).val.transpose = _
    rw [← map_inv, coe_diagonalTorusUnits, Matrix.diagonal_transpose]
  rw [Endoscopy.glTwist_one, twist_apply, ht, reflection_diag]
  rfl

omit [NumberField k] in
private theorem diag_iff (g : RationalGL k 2) : g ∈ diagonal k ↔ IsDiagonalGL g := by
  constructor
  · rintro ⟨t, rfl⟩
    exact isDiagonalGL_diagonalTorusUnits t
  · intro h
    exact ⟨_, diagonalTorusUnits_diagUnits h⟩

omit [NumberField k] in
private theorem reflection_special : J ∈ special k := by
  apply Units.ext
  change (signedAntidiagonal 2 k).det = 1
  norm_num [Matrix.det_fin_two, signedAntidiagonal, Fin.rev]

omit [NumberField k] in
private theorem reflection_not_diag : J ∉ diagonal k := by
  intro h
  have he := (diag_iff J).mp h 0 1 (by decide)
  change signedAntidiagonal 2 k 0 1 = 0 at he
  norm_num [signedAntidiagonal, Fin.rev] at he

private theorem mem_rational_diag (g : RationalGL k 2) :
    ρ g ∈ (diagonal k).map ρ ↔ g ∈ diagonal k :=
  ⟨fun ⟨_, hx, h⟩ => AdelicGL.rational_injective k 2 h ▸ hx, fun h => ⟨_, h, rfl⟩⟩

private theorem map_diag_iff (e : AdelicGL k 2 ≃* AdelicGL k 2)
    (f : (ULift.{0} (Fin 2) → kˣ) → (ULift.{0} (Fin 2) → kˣ))
    (hf : Function.Involutive f) (he : ∀ t, e (ρ (D t)) = ρ (D (f t))) :
    ∀ x, x ∈ (diagonal k).map ρ ↔ e x ∈ (diagonal k).map ρ := by
  apply (map_eq_self_iff e _).mp
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨f t, rfl⟩, (he t).symm⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨f t, rfl⟩, rfl⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, he, hf]

private theorem reflection_normalizes :
    ∀ x, x ∈ (diagonal k).map ρ ↔ reflection k * x * (reflection k)⁻¹ ∈ (diagonal k).map ρ := by
  apply map_diag_iff (MulAut.conj (reflection k)) (fun t i => t ⟨i.down.rev⟩)
  · intro t
    funext i
    simp
  · intro t
    rw [MulAut.conj_apply, reflection, ← map_inv, ← map_mul, ← map_mul, reflection_diag]

private theorem pinned_normalizes :
    ∀ x, x ∈ (diagonal k).map ρ ↔ pinned k x ∈ (diagonal k).map ρ := by
  apply map_diag_iff (pinned k) (fun t i => (t ⟨i.down.rev⟩)⁻¹)
  · intro t
    funext i
    simp
  · intro t
    rw [pinned_rational, twist_diag]

private def pair (F : Type) [Field F] [NumberField F] : ULift.{0} (Fin 2) → Fˣ :=
  let a : Fˣ := Units.mk0 2 (by norm_num)
  fun i => if i.down = 0 then a else a⁻¹

private theorem pair_special : D (pair k) ∈ special k := by
  apply Units.ext
  change (D (pair k)).val.det = 1
  rw [coe_diagonalTorusUnits, Matrix.det_fin_two]
  norm_num [pair, Matrix.diagonal_apply]

private theorem pair_separates : ((pair k ⟨0⟩ : kˣ) : k) ≠ (pair k ⟨1⟩ : kˣ) := by
  norm_num [pair]

private theorem monomial (g : RationalGL k 2) (h : g * D (pair k) * g⁻¹ ∈ diagonal k) :
    g ∈ diagonal k ∨ g * J⁻¹ ∈ diagonal k := by
  obtain ⟨t, ht⟩ := h
  have eq : g * D (pair k) = D t * g := mul_inv_eq_iff_eq_mul.mp ht.symm
  have row (i j : Fin 2) (hij : g.val i j ≠ 0) : (pair k ⟨j⟩ : k) = (t ⟨i⟩ : k) := by
    have e := congrArg (fun a : RationalGL k 2 => a.val i j) eq
    rw [Units.val_mul, Units.val_mul, coe_diagonalTorusUnits, coe_diagonalTorusUnits,
      Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (g.val i j)] at e
    exact mul_left_cancel₀ hij e
  have hz (i : Fin 2) : g.val i 0 = 0 ∨ g.val i 1 = 0 := by
    by_contra! hn
    exact pair_separates ((row i 0 hn.1).trans (row i 1 hn.2).symm)
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two] at hdet
  rcases hz 0 with ha | hb <;> rcases hz 1 with hc | hd
  · simp [ha, hc] at hdet
  · right
    apply (diag_iff _).mpr
    intro i j hij
    rw [Units.val_mul]
    change (g.val * (signedAntidiagonal 2 k).transpose) i j = 0
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, signedAntidiagonal, Fin.rev, ha, hd] at *
  · left
    apply (diag_iff _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · simp [hb, hd] at hdet

private theorem normalizer_cases {Γ T : Subgroup (AdelicGL k 2)}
    (hΓ : Γ ≤ (ρ).range) (hS : (special k).map ρ ≤ Γ) (hT : T = (diagonal k).map ρ ⊓ Γ)
    {x : AdelicGL k 2} (hx : x ∈ rationalNormalizer Γ T) :
    x ∈ T ∨ x * (reflection k)⁻¹ ∈ T := by
  obtain ⟨hn, hxΓ⟩ := mem_rationalNormalizer_iff.mp hx
  obtain ⟨g, rfl⟩ := hΓ hxΓ
  have hpair : ρ (D (pair k)) ∈ T := by
    rw [hT]
    exact ⟨⟨_, ⟨pair k, rfl⟩, rfl⟩, hS ⟨_, pair_special, rfl⟩⟩
  have hconj := (hn _).mp hpair
  rw [hT, ← map_inv, ← map_mul, ← map_mul] at hconj
  rw [hT]
  rcases monomial g ((mem_rational_diag _).mp hconj.1) with h | h
  · exact Or.inl ⟨⟨_, h, rfl⟩, hxΓ⟩
  · refine Or.inr ⟨⟨_, h, by rw [map_mul, map_inv]⟩, Γ.mul_mem hxΓ (Γ.inv_mem ?_)⟩
    exact hS ⟨_, reflection_special, rfl⟩

private theorem torus {Γ : Subgroup (AdelicGL k 2)} {θ : AdelicGL k 2 ≃* AdelicGL k 2}
    (L : LeviDatum (AdelicGL k 2) Γ θ)
    (hΓ : Γ ≤ (ρ).range) (hS : (special k).map ρ ≤ Γ)
    (hT : L.MF = (diagonal k).map ρ ⊓ Γ) (hθ : ∀ x, x ∈ L.MF ↔ θ x ∈ L.MF)
    (hp : L.IsProper) (hd₁ : L.det 1 = 0)
    (hd₂ : reflection k ∉ L.MF → L.det (reflection k) = -2) : TorusCalculation k L := by
  have h₁ : 1 ∈ twistedNormalizer Γ L.MF θ := by
    apply mem_twistedNormalizer_iff.mpr
    exact ⟨Γ.one_mem, fun x => by simpa using hθ x⟩
  have hJ : reflection k ∈ Γ := hS ⟨_, reflection_special, rfl⟩
  have hn : reflection k ∈ rationalNormalizer Γ L.MF := by
    apply mem_rationalNormalizer_iff.mpr
    refine ⟨fun x => ?_, hJ⟩
    rw [hT, Subgroup.mem_inf, Subgroup.mem_inf, reflection_normalizes x,
      (Subgroup.mem_normalizer_iff.mp (Γ.le_normalizer hJ) x)]
  have h₂ : reflection k ∈ twistedNormalizer Γ L.MF θ := by
    simpa using mul_mem_twistedNormalizer hn h₁
  have hout : reflection k ∉ L.MF := by
    rw [hT]
    exact fun h => reflection_not_diag ((mem_rational_diag J).mp h.1)
  let p : TwistedClass Γ L.MF θ := ⟦⟨1, h₁⟩⟧
  let q : TwistedClass Γ L.MF θ := ⟦⟨reflection k, h₂⟩⟧
  have dp : L.classDet p = 0 := hd₁
  have dq : L.classDet q = -2 := hd₂ hout
  have hcases : ∀ x : TwistedClass Γ L.MF θ, x = p ∨ x = q := by
    intro x
    refine Quotient.inductionOn x ?_
    intro d
    have hr : d.val ∈ rationalNormalizer Γ L.MF := by
      simpa using mul_inv_mem_rationalNormalizer h₁ d.property
    rcases normalizer_cases hΓ hS hT hr with h | h
    · left
      symm
      apply Quotient.sound
      change d.val * (1 : AdelicGL k 2)⁻¹ ∈ L.MF
      simpa using h
    · exact Or.inr (Quotient.sound h).symm
  have hw : weylOrder Γ L.MF = 2 := by
    let _ : Nonempty (TwistedClass Γ L.MF θ) := ⟨p⟩
    rw [← nat_card_twistedClass (θ := θ), Nat.card_eq_two_iff]
    refine ⟨p, q, ?_, ?_⟩
    · intro he
      rw [he, dq] at dp
      norm_num at dp
    · ext x
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true] using hcases x
  refine ⟨hp, hw, h₁, hd₁, h₂, dq, ?_, ?_, ?_⟩
  · intro r
    exact (hcases r.val).resolve_left fun h => r.property (h ▸ dp)
  · rw [LeviDatum.coefficient, hw, Nat.card_unique, Nat.card_perm, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_num [Nat.factorial]
  · change L.coefficient q = _
    rw [LeviDatum.coefficient, hw, dq]
    norm_num

private theorem gl (tw : Bool) : TorusCalculation k (glTorus k tw) := by
  classical
  refine torus _ le_rfl (Subgroup.map_le_range _ _) (inf_of_le_left (Subgroup.map_le_range _ _)).symm
    ?_ ?_ ?_ ?_
  · cases tw
    · exact fun _ => Iff.rfl
    · exact pinned_normalizes
  · change diagonalLine ≠ ⊤
    intro h
    have hh : ![(1 : ℝ), 0] ∈ diagonalLine := by rw [h]; exact Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hh
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    simp at h0 h1
    linarith
  · cases tw
    · simp only [LeviDatum.det, glTorus, Subgroup.one_mem, ite_true, Bool.false_eq_true, ite_false]
      apply quotientDet_one_sub_one
    · simp only [LeviDatum.det, glTorus, Subgroup.one_mem, ite_true, pinnedHeight]
      apply quotientDet_swap_twist_sub_one
  · intro hn
    change reflection k ∉ (diagonal k).map ρ at hn
    cases tw
    · simp only [LeviDatum.det, glTorus, hn, Bool.false_eq_true, ite_false]
      exact quotientDet_swap_sub_one
    · simp only [LeviDatum.det, glTorus, hn, ite_false, ite_true]
      apply quotientDet_twist_sub_one

private theorem sl : TorusCalculation k (slTorus k) := by
  classical
  have hf : Module.finrank ℝ ((Fin 1 → ℝ) ⧸ (⊥ : Submodule ℝ (Fin 1 → ℝ))) = 1 := by
    simpa using Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ (Fin 1 → ℝ))
  refine torus _ (Subgroup.map_le_range _ _) le_rfl
    (Subgroup.map_inf _ _ _ (AdelicGL.rational_injective k 2)) (fun _ => Iff.rfl) ?_ ?_ ?_
  · exact (bot_ne_top : (⊥ : Submodule ℝ (Fin 1 → ℝ)) ≠ ⊤)
  · simp only [LeviDatum.det, slTorus, Subgroup.one_mem, ite_true]
    have hz : quotientDet (⊥ : Submodule ℝ (Fin 1 → ℝ)) (1 - 1) bot_le = 0 := by
      rw [quotientDet_eq_pow _ _ _ 0 (fun v => by simp), hf, pow_one]
    exact hz
  · intro hn
    change reflection k ∉ (diagonal k ⊓ special k).map ρ at hn
    simp only [LeviDatum.det, slTorus, hn, ite_false]
    refine (quotientDet_eq_pow (⊥ : Submodule ℝ (Fin 1 → ℝ)) (-1 - 1) bot_le (-2) ?_).trans
      (by rw [hf, pow_one])
    intro v
    rw [Submodule.mem_bot, sub_eq_zero]
    ext i
    simp
    ring

private theorem central : (centralDeterminant (-1 : ℝ →ₗ[ℝ] ℝ))⁻¹ = 1 / 2 := by
  let e : ℝ →ₗ[ℝ] ℝ := 1 - (-1)
  have he (x : ℝ) : e x = 2 * x := by simp [e, two_mul]
  have hk : LinearMap.ker e = ⊥ := by
    ext x
    simp [he]
  have hf : Module.finrank ℝ (ℝ ⧸ LinearMap.ker e) = 1 := by
    rw [hk]
    simpa using Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ ℝ)
  have hs : LinearMap.ker e ≤ (LinearMap.ker e).comap e := by rw [hk]; exact bot_le
  change |quotientDet (LinearMap.ker e) e hs|⁻¹ = _
  rw [quotientDet_eq_pow _ _ _ 2 (fun x => by simp [he]), hf, pow_one]
  norm_num

/-- The proper rank-one weights, including the action of the split pinned involution. -/
theorem rankOne : RankOneStatement := by
  intro F _ _
  refine ⟨pinned_rational, fun t => ⟨reflection_diag t, twist_diag t⟩,
    gl false, sl, gl true, ?_, central⟩
  intro x
  ext i
  fin_cases i <;> simp [pinnedHeight, swapCoordinates, twistTranspose]

end Langlands.Stabilization.Spectral.RankOne
