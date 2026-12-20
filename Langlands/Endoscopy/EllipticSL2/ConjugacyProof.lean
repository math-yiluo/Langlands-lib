import Langlands.Endoscopy.EllipticSL2.Conjugacy
import Langlands.Endoscopy.EllipticSL2.RegularProof
import Mathlib.Tactic.LinearCombination

/-! # Determinants of transporters in the elliptic trace fibre -/

noncomputable section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

universe u v

variable {F : Type u} [Field F] {γ δ : SL(2, F)}

private theorem conj_iff_intertwines (g : GL (Fin 2) F) :
    g * toGL γ * g⁻¹ = toGL δ ↔ g.val * γ.val = δ.val * g.val := by
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

private theorem trace_of_transporter {g : GL (Fin 2) F}
    (h : g * toGL γ * g⁻¹ = toGL δ) : δ.val.trace = γ.val.trace := by
  change (toGL δ).val.trace = γ.val.trace
  rw [← h]
  exact Matrix.trace_units_conj g γ.val

private theorem shifted_det (A : SL(2, F)) (x : F) :
    (A.val - x • (1 : Matrix (Fin 2) (Fin 2) F)).det =
      1 - x * A.val.trace + x ^ 2 := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  linear_combination h

/-- The columns are `(δ − aI)e₂` and `b e₂`. -/
private theorem transporter_of_trace {d : F} {z : Torus d} (hb : z.val.val.im ≠ 0)
    (hn : ∀ x : F, ((embed d z).val - x • (1 : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
    (ht : δ.val.trace = (embed d z).val.trace) :
    ∃ g : GL (Fin 2) F, g * toGL (embed d z) * g⁻¹ = toGL δ := by
  have hq : δ.val 0 1 ≠ 0 := by
    intro h
    apply hn (δ.val 1 1)
    rw [shifted_det, ← ht, ← shifted_det]
    simp [Matrix.det_fin_two, h]
  let G := !![δ.val 0 1, 0; δ.val 1 1 - z.val.val.re, z.val.val.im]
  have hG : G.det ≠ 0 := by
    simpa [G, Matrix.det_fin_two] using mul_ne_zero hq hb
  refine ⟨GeneralLinearGroup.mkOfDetNeZero G hG, (conj_iff_intertwines _).mpr ?_⟩
  change G * (embed d z).val = δ.val * G
  have hz := (embed d z).property
  have hd := δ.property
  rw [embed_val, matrix_apply, Matrix.det_fin_two_of] at hz
  rw [Matrix.det_fin_two] at hd
  rw [embed_val, matrix_apply, Matrix.trace_fin_two_of, Matrix.trace_fin_two] at ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G, embed_val, matrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -δ.val 0 1 * ht
  · linear_combination hd - hz - δ.val 1 1 * ht
  · ring

private theorem geometric_of_transporter (K : Type v) [Field K] [Algebra F K] [IsAlgClosed K]
    {g : GL (Fin 2) F} (h : g * toGL γ * g⁻¹ = toGL δ) :
    IsConj (SpecialLinearGroup.map (algebraMap F K) γ)
      (SpecialLinearGroup.map (algebraMap F K) δ) := by
  let f := algebraMap F K
  let G := GeneralLinearGroup.map f g
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq G.val.det⁻¹ zero_lt_two
  have hd : (c • G.val).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ (GeneralLinearGroup.det_ne_zero G)]
  refine isConj_iff.mpr ⟨⟨c • G.val, hd⟩, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  change (c • G.val) * f.mapMatrix γ.val = f.mapMatrix δ.val * (c • G.val)
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have he := congrArg f.mapMatrix ((conj_iff_intertwines g).mp h)
  rw [map_mul, map_mul] at he
  exact congrArg (c • ·) he

private theorem trace_of_geometric {K : Type v} [Field K] [Algebra F K]
    (h : IsConj (SpecialLinearGroup.map (algebraMap F K) γ)
      (SpecialLinearGroup.map (algebraMap F K) δ)) : δ.val.trace = γ.val.trace := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have he := congrArg toGL hg
  rw [map_mul, map_mul, map_inv] at he
  apply (algebraMap F K).injective
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  exact trace_of_transporter he

private theorem centralizer_determinants {d : F} {z : Torus d}
    (hb : z.val.val.im ≠ 0) (t : Fˣ) :
    t ∈ (Units.map (Algebra.norm F (S := Extension d))).range ↔
      ∃ c : GL (Fin 2) F, Commute c (toGL (embed d z)) ∧ GeneralLinearGroup.det c = t := by
  have hcent := commute_toGL_embed_iff z (isUnit_iff_ne_zero.mpr hb)
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Units.map (matrix d).toMonoidHom w, (hcent _).mpr ?_, Units.ext (det_matrix w.val)⟩
    exact ⟨w, rfl, fun w' hw' => Units.ext (matrix_injective d hw')⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨w, hw, -⟩ := (hcent c).mp hc
    exact ⟨w, Units.ext ((det_matrix w.val).symm.trans (congrArg Matrix.det hw))⟩

private theorem lift_det_one {g : GL (Fin 2) F} (h : GeneralLinearGroup.det g = 1) :
    ∃ s : SL(2, F), toGL s = g := by
  change g ∈ (toGL : SL(2, F) →* GL (Fin 2) F).range
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  exact h

private theorem centralizes_iff {G : Type*} [Group G] {x y z g k : G}
    (hg : g * x * g⁻¹ = y) (hk : k * x * k⁻¹ = z) (h : G) :
    Commute (g⁻¹ * h * k) x ↔ h * z * h⁻¹ = y := by
  rw [mul_inv_eq_iff_eq_mul, ← hg, ← hk]
  conv_rhs => rw [← mul_right_cancel_iff (a := k), ← mul_left_cancel_iff (a := g⁻¹)]
  simp [Commute, SemiconjBy, mul_assoc]

private theorem compare_transporters {N : Subgroup Fˣ}
    (hN : ∀ t, t ∈ N ↔ ∃ c : GL (Fin 2) F, Commute c (toGL γ) ∧ GeneralLinearGroup.det c = t)
    {δ' : SL(2, F)} {g k : GL (Fin 2) F}
    (hg : g * toGL γ * g⁻¹ = toGL δ) (hk : k * toGL γ * k⁻¹ = toGL δ') :
    (QuotientGroup.mk (GeneralLinearGroup.det g) : Fˣ ⧸ N) =
      QuotientGroup.mk (GeneralLinearGroup.det k) ↔ IsConj δ δ' := by
  rw [QuotientGroup.eq, hN, isConj_comm, isConj_iff]
  constructor
  · rintro ⟨c, hc, hd⟩
    have hone : GeneralLinearGroup.det (g * c * k⁻¹) = 1 := by
      simp [hd, mul_assoc]
    obtain ⟨s, hs⟩ := lift_det_one hone
    refine ⟨s, SpecialLinearGroup.toGL_injective ?_⟩
    rw [map_mul, map_mul, map_inv, hs]
    apply (centralizes_iff hg hk _).mp
    simpa [mul_assoc] using hc
  · rintro ⟨s, hs⟩
    refine ⟨g⁻¹ * toGL s * k, (centralizes_iff hg hk _).mpr ?_, by simp⟩
    rw [← map_inv, ← map_mul, ← map_mul, hs]

private theorem label_exists {N : Subgroup Fˣ}
    (hN : ∀ t, t ∈ N ↔ ∃ c : GL (Fin 2) F, Commute c (toGL γ) ∧ GeneralLinearGroup.det c = t)
    (horbit : ∀ δ : SL(2, F), δ.val.trace = γ.val.trace →
      ∃ g : GL (Fin 2) F, g * toGL γ * g⁻¹ = toGL δ) :
    let fibre := {δ : SL(2, F) // δ.val.trace = γ.val.trace}
    ∃ label : fibre → Fˣ ⧸ N, Function.Surjective label ∧
      (∀ δ : fibre, ∀ g : GL (Fin 2) F, g * toGL γ * g⁻¹ = toGL δ.val →
        label δ = QuotientGroup.mk (GeneralLinearGroup.det g)) ∧
      (∀ δ δ' : fibre, label δ = label δ' ↔ IsConj δ.val δ'.val) := by
  intro fibre
  let T (δ : fibre) := Classical.choose (horbit δ.val δ.property)
  have hT (δ : fibre) : T δ * toGL γ * (T δ)⁻¹ = toGL δ.val :=
    Classical.choose_spec (horbit δ.val δ.property)
  let label (δ : fibre) : Fˣ ⧸ N := QuotientGroup.mk (GeneralLinearGroup.det (T δ))
  have he (δ : fibre) (g : GL (Fin 2) F) (hg : g * toGL γ * g⁻¹ = toGL δ.val) :
      label δ = QuotientGroup.mk (GeneralLinearGroup.det g) :=
    (compare_transporters hN (hT δ) hg).mpr (IsConj.refl δ.val)
  refine ⟨label, ?_, he, fun δ δ' => compare_transporters hN (hT δ) (hT δ')⟩
  intro x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) t
  have hd : GeneralLinearGroup.det (g * toGL γ * g⁻¹) = 1 := by simp
  obtain ⟨δ, hδ⟩ := lift_det_one hd
  exact ⟨⟨δ, trace_of_transporter hδ.symm⟩, he _ g hδ.symm⟩

private theorem sign_transporter {d : F} (z : Torus d) :
    ∃ J : GL (Fin 2) F, J * toGL (embed d z) * J⁻¹ = toGL ((embed d z)⁻¹) ∧
      GeneralLinearGroup.det J = -1 := by
  let D : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]
  have hD : D.det = -1 := by simp [D, Matrix.det_fin_two]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero D (by simp [hD]),
    (conj_iff_intertwines _).mpr ?_, Units.ext hD⟩
  change D * (embed d z).val = ((embed d z)⁻¹).val * D
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j <;> simp [D, embed_val, matrix_apply, Fin.sum_univ_two]

/-- In the elliptic trace fibre, the determinant modulo norms classifies rational conjugacy. -/
theorem conjugacy : ConjugacyStatement.{u, v} := by
  intro F _ _ d _ z hb γ N fibre
  have hn := det_embed_sub_scalar_ne_zero z hb
  have horbit (δ : SL(2, F)) (ht : δ.val.trace = γ.val.trace) :=
    transporter_of_trace hb hn ht
  have hN := centralizer_determinants hb
  refine ⟨?_, fun δ => ⟨horbit δ, ?_⟩, label_exists hN horbit, ?_⟩
  · intro K _ _ _ δ i
    refine ⟨trace_of_geometric, fun ht => ?_⟩
    obtain ⟨g, hg⟩ := horbit δ ht
    exact geometric_of_transporter K hg
  · rintro ⟨g, hg⟩
    exact trace_of_transporter hg
  · obtain ⟨J, hJ, hd⟩ := sign_transporter z
    have hid : (1 : GL (Fin 2) F) * toGL γ * 1⁻¹ = toGL γ := by simp
    rw [← compare_transporters hN hid hJ, QuotientGroup.eq, map_one, hd, inv_one, one_mul]

end Langlands.Endoscopy.EllipticSL2
