import Langlands.Group.DiagonalTorusLieAlgebra
import Langlands.Group.Mostow.JordanClosure
import Langlands.Stabilization.Elliptic.DualModel.CurveExponential
import Langlands.Endoscopy.Cover.PinnedDualGroupRootsForward
import Langlands.Representation.RealReductive.HarishChandraTraceCompression
import Langlands.Algebra.HarishChandra.CartanRootCount

/-! # Roots of a diagonalized torus: polynomial root curves versus Cartan weights -/

noncomputable section

open Matrix NormedSpace Langlands.LinearLieGroup Multiplicative
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.MatrixGroupLieAlgebra
open Langlands.Group.MatrixTorusFixingInner
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.Group.DiagonalTorusLie

variable {X : Type*} [AddCommGroup X] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- A nonzero `x` in a free lattice is detected by an additive complex functional. -/
theorem exists_addMonoidHom_ne_zero [Module.Free ℤ X] {x : X} (hx : x ≠ 0) :
    ∃ H : X →+ ℂ, H x ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (eq_of_forall_addMonoidHom fun H => by rw [h H, map_zero])

/-- A nonzero `x` in a free lattice takes every value in `ℂˣ` under some character. -/
theorem exists_char_apply_eq [Module.Free ℤ X] {x : X} (hx : x ≠ 0) (c : ℂˣ) :
    ∃ z : Multiplicative X →* ℂˣ, z (ofAdd x) = c := by
  obtain ⟨H, hH⟩ := exists_addMonoidHom_ne_zero hx
  refine ⟨expChar ((Complex.log c / H x) • H), Units.ext ?_⟩
  rw [coe_expChar_apply, AddMonoidHom.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hH,
    Complex.exp_log (Units.ne_zero c)]

/-- If `⁅A, V⁆ = c V`, then `⁅A, V ^ m⁆ = m c V ^ m`. -/
theorem commutator_pow {A V : Mat} {c : ℂ} (h : A * V - V * A = c • V) (m : ℕ) :
    A * V ^ m - V ^ m * A = ((m : ℂ) * c) • V ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : A * V ^ (m + 1) - V ^ (m + 1) * A =
        (A * V ^ m - V ^ m * A) * V + V ^ m * (A * V - V * A) := by
      rw [pow_succ]
      noncomm_ring
    rw [e, ih, h, Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- An eigenvector `V` of the commutator map `⁅A, ·⁆` for a nonzero eigenvalue is nilpotent. -/
theorem isNilpotent_of_commutator {A V : Mat} {c : ℂ} (hc : c ≠ 0)
    (h : A * V - V * A = c • V) : IsNilpotent V := by
  rw [← Matrix.isNilpotent_toLin'_iff]
  apply Langlands.RealReductive.isNilpotent_of_complex_power_traces
  intro k
  rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]
  have ht := congrArg Matrix.trace (commutator_pow h (k + 1))
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, smul_eq_mul] at ht
  have hk : ((k + 1 : ℕ) : ℂ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast k.succ_ne_zero) hc
  exact (mul_eq_zero.mp ht.symm).resolve_left hk

section Torus

variable (j : (Multiplicative X →* ℂˣ) →* GL (Fin n) ℂ) {p : GL (Fin n) ℂ} {w : Fin n → X}

/-- The commutator with `torusLie H` is diagonal in the matrix units of the basis given by `p`. -/
theorem conj_commutator_torusLie_apply (H : X →+ ℂ) (V : Mat) (i k : Fin n) :
    conj p (torusLie p w H * V - V * torusLie p w H) i k =
      (H (w i) - H (w k)) * conj p V i k := by
  rw [conj_commutator, conj_torusLie,
    commutator_apply_of_mem_offDiagZero (fun a b hab => diagonal_apply_ne _ hab),
    diagonal_apply_eq, diagonal_apply_eq]

/-- Conjugation by `j z` acts on the matrix units of the basis given by `p` through the weights. -/
theorem conj_conj_apply
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (z : Multiplicative X →* ℂˣ) (M : Mat) (i k : Fin n) :
    conj p (conj (j z) M) i k =
      (z (ofAdd (w i)) : ℂ) * conj p M i k * ((z (ofAdd (w k)))⁻¹ : ℂˣ) := by
  have h1 : conj p (conj (j z) M) = conj (p * j z * p⁻¹) (conj p M) := by
    rw [← conj_mul_left, ← conj_mul_left]
    congr 1
    group
  have h2 : (((p * j z * p⁻¹)⁻¹ : GL (Fin n) ℂ) : Mat) =
      diagonal fun i => (((z (ofAdd (w i)))⁻¹ : ℂˣ) : ℂ) := by
    have e : (p * j z * p⁻¹)⁻¹ = p * j z⁻¹ * p⁻¹ := by
      rw [show j z⁻¹ = (j z)⁻¹ from map_inv j z]
      group
    rw [e, hp]
    rfl
  rw [h1, conj, h2, hp, mul_diagonal, diagonal_mul]

/-- A matrix rescaled by `z(x)` under conjugation by every `j z` is an eigenvector of the
commutators with the torus Lie algebra, with eigenvalue `H x`. -/
theorem commutator_torusLie_of_conj
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    {V : Mat} {x : X} (hV : ∀ z, conj (j z) V = (z (ofAdd x) : ℂ) • V) (H : X →+ ℂ) :
    torusLie p w H * V - V * torusLie p w H = H x • V := by
  rw [← conj_inv_conj p (torusLie p w H * V - V * torusLie p w H), ← conj_inv_conj p (H x • V)]
  congr 1
  ext i k
  rw [conj_commutator_torusLie_apply, conj_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases hV0 : conj p V i k = 0
  · rw [hV0, mul_zero, mul_zero]
  · have hx : w i - w k = x := by
      apply Langlands.Stabilization.Elliptic.DualRealization.eq_of_forall_char
      intro z
      have h := conj_conj_apply j hp z V i k
      rw [hV z, conj_smul, Matrix.smul_apply, smul_eq_mul] at h
      apply Units.ext
      rw [ofAdd_sub, map_div, Units.val_div_eq_div_val]
      have hz : ((z (ofAdd (w k)) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have h' : (z (ofAdd x) : ℂ) * conj p V i k * (z (ofAdd (w k)) : ℂ) =
          (z (ofAdd (w i)) : ℂ) * conj p V i k := by
        rw [h, mul_assoc, mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ hz, mul_one]
      rw [div_eq_iff hz]
      apply mul_right_cancel₀ hV0
      rw [← h']
      ring
    rw [← hx, map_sub]

/-- An eigenvector of all commutators `⁅torusLie H, ·⁆`, with eigenvalues `c H`, has `c H` equal to
`H (w i - w k)` at every nonzero entry `(i, k)` in the basis given by `p`. -/
theorem eq_of_commutator_torusLie {V : Mat} {c : (X →+ ℂ) → ℂ}
    (hV : ∀ H, torusLie p w H * V - V * torusLie p w H = c H • V) {i k : Fin n}
    (hik : conj p V i k ≠ 0) (H : X →+ ℂ) : c H = H (w i - w k) := by
  have h := congrFun (congrFun (congrArg (conj p) (hV H)) i) k
  rw [conj_commutator_torusLie_apply, conj_smul, Matrix.smul_apply, smul_eq_mul] at h
  rw [map_sub]
  exact (mul_right_cancel₀ hik h).symm

end Torus

/-! ### Root curves and Cartan weights -/

/-- An algebraic root subgroup of `G` for the torus `j`, with weight `x`: a nonzero `x` together with
an injective additive one-parameter subgroup of `G` with polynomial entries, rescaled by `z(x)` under
conjugation by every `j z`. -/
def IsCurveRoot (G : Subgroup (GL (Fin n) ℂ)) (j : (Multiplicative X →* ℂˣ) →* GL (Fin n) ℂ)
    (x : X) : Prop :=
  x ≠ 0 ∧ ∃ u : ℂ → GL (Fin n) ℂ, Function.Injective u ∧
    (∀ r s, u (r + s) = u r * u s) ∧ (∀ r, u r ∈ G) ∧
    (∀ i k, ∃ q : Polynomial ℂ, ∀ r, (u r).val i k = q.eval r) ∧
    ∀ z r, j z * u r * (j z)⁻¹ = u ((z (ofAdd x) : ℂ) * r)

section Count

variable (j : (Multiplicative X →* ℂˣ) →* GL (Fin n) ℂ) {p : GL (Fin n) ℂ} {w : Fin n → X}
  {G : Subgroup (GL (Fin n) ℂ)} (hG : IsPolynomiallyDefined G)

/-- The velocity of a root curve is a nonzero vector of the Lie algebra of `G` on which the
commutators with the torus Lie algebra act by the weight. -/
theorem exists_mem_of_isCurveRoot
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    {x : X} (hx : IsCurveRoot G j x) :
    ∃ V ∈ lieAlgebra G hG, V ≠ 0 ∧
      ∀ H : X →+ ℂ, torusLie p w H * V - V * torusLie p w H = H x • V := by
  obtain ⟨-, u, hinj, hadd, hmem, hpoly, hconj⟩ := hx
  let hu : Langlands.Stabilization.Elliptic.DualModelConstruction.PolyCurve u := ⟨hadd, hpoly⟩
  refine ⟨hu.velocity, ?_, hu.velocity_ne_zero hinj,
    commutator_torusLie_of_conj j hp (fun z => ?_)⟩
  · rw [mem_lieAlgebra_iff]
    intro t
    have he : expUnit Mat (t • hu.velocity) = u t := by
      apply Units.ext
      rw [coe_expUnit, hu.val_eq_exp]
      congr 1
    rw [he]
    exact hmem _
  · exact Langlands.Endoscopy.Cover.RootsForward.velocity_conj hu (j z) _ (hconj z)

/-- A nonzero vector of the Lie algebra of `G` on which the commutators with the torus Lie algebra
act by a nonzero `x` exponentiates to a root curve with weight `x`. -/
theorem isCurveRoot_of_commutator [Module.Free ℤ X]
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    {V : Mat} (hV : V ∈ lieAlgebra G hG) (hV0 : V ≠ 0) {x : X} (hx0 : x ≠ 0)
    (hc : ∀ H : X →+ ℂ, torusLie p w H * V - V * torusLie p w H = H x • V) :
    IsCurveRoot G j x := by
  obtain ⟨H₁, hH₁⟩ := exists_addMonoidHom_ne_zero hx0
  obtain ⟨N, hN⟩ := isNilpotent_of_commutator hH₁ (hc H₁)
  have hconjV : ∀ z, conj (j z) V = (z (ofAdd x) : ℂ) • V := by
    intro z
    obtain ⟨H, rfl⟩ := exists_expChar_eq z
    rw [← expUnit_torusLie j hp H, conj_expUnit_of_commutator (hc H), coe_expChar_apply]
  let u : ℂ → GL (Fin n) ℂ := fun r => expUnit Mat (r • V)
  have hadd : ∀ r s, u (r + s) = u r * u s := by
    intro r s
    apply Units.ext
    simp only [u, coe_expUnit, Units.val_mul, add_smul]
    exact exp_add_of_commute (((Commute.refl V).smul_left r).smul_right s)
  have hconjU : ∀ z r, j z * u r * (j z)⁻¹ = u ((z (ofAdd x) : ℂ) * r) := by
    intro z r
    simp only [u]
    rw [← expUnit_conj]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul]
    change r • conj (j z) V = _
    rw [hconjV, smul_smul, mul_comm]
  have hinj : Function.Injective u := by
    intro r s hrs
    by_contra hne
    have hd : r - s ≠ 0 := sub_ne_zero.mpr hne
    have h1 : u (r - s) = 1 := by
      have h := hadd (r - s) s
      rw [sub_add_cancel, hrs] at h
      exact mul_eq_right.mp h.symm
    have hall : ∀ c : ℂ, u c = 1 := by
      intro c
      by_cases hc0 : c = 0
      · subst hc0
        apply Units.ext
        simp [u]
      · obtain ⟨z, hz⟩ := exists_char_apply_eq hx0 (Units.mk0 (c / (r - s)) (div_ne_zero hc0 hd))
        have h := hconjU z (r - s)
        rw [h1, mul_one, mul_inv_cancel, hz, Units.val_mk0, div_mul_cancel₀ c hd] at h
        exact h.symm
    apply hV0
    have hmem : V ∈ (⊥ : Submodule ℝ Mat) := by
      apply mem_of_forall_expUnit_sub_one_mem
      intro t
      have he : expUnit Mat (t • V) = u t := by
        simp only [u]
        congr 1
      rw [he, hall, Units.val_one, sub_self]
      exact Submodule.zero_mem _
    exact (Submodule.mem_bot ℝ).mp hmem
  have hpoly : ∀ i k, ∃ q : Polynomial ℂ, ∀ r, (u r).val i k = q.eval r := by
    intro i k
    refine ⟨∑ m ∈ Finset.range N,
      Polynomial.C (((m.factorial : ℂ)⁻¹) * (V ^ m) i k) * Polynomial.X ^ m, fun r => ?_⟩
    have hE : ((u r : GL (Fin n) ℂ) : Mat) =
        ∑ m ∈ Finset.range N, ((m.factorial : ℂ)⁻¹ * r ^ m) • V ^ m := by
      simp only [u, coe_expUnit]
      exact Langlands.Group.Mostow.exp_smul_eq_sum_of_pow_eq_zero V hN r
    rw [hE, Matrix.sum_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  exact ⟨hx0, u, hinj, hadd, fun r => expUnit_complex_smul_mem hV r, hpoly, hconjU⟩

/-- The nonzero weights of the torus Lie algebra on the Lie algebra of `G` correspond to the
weights of the root curves: `x` gives the weight `torusLie H ↦ H x`. -/
theorem card_weights_eq_card_roots [Module.Free ℤ X] (hj : Function.Injective j)
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range) (hSG : j.range ≤ G) :
    Nat.card {α : (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl → ℂ //
        α ≠ 0 ∧ LieModule.weightSpace (lieAlgebra G hG) α ≠ ⊥} =
      Nat.card {x : X // IsCurveRoot G j x} := by
  set e := torusCartanEquiv j hG hj hp hS hSG with he
  have hcoe : ∀ h : (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl,
      ((h : lieAlgebra G hG) : Mat) = torusLie p w (e.symm h) := by
    intro h
    conv_lhs => rw [← e.apply_symm_apply h]
    exact coe_torusCartanEquiv j hG hj hp hS hSG _
  have hmemW : ∀ (α : (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl → ℂ)
      (v : lieAlgebra G hG), v ∈ LieModule.weightSpace (lieAlgebra G hG) α ↔
        ∀ H, torusLie p w H * v - v * torusLie p w H = α (e H) • (v : Mat) := by
    intro α v
    rw [LieModule.mem_weightSpace]
    constructor
    · intro h H
      have h' := congrArg Subtype.val (h (e H))
      rw [LieSubalgebra.coe_bracket_of_module, LieSubalgebra.coe_bracket, Ring.lie_def, hcoe,
        e.symm_apply_apply, SetLike.val_smul] at h'
      exact h'
    · intro h y
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket_of_module, LieSubalgebra.coe_bracket, Ring.lie_def, hcoe,
        SetLike.val_smul, h, e.apply_symm_apply]
  let Φ : {x : X // IsCurveRoot G j x} →
      {α : (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl → ℂ //
        α ≠ 0 ∧ LieModule.weightSpace (lieAlgebra G hG) α ≠ ⊥} := fun x =>
    ⟨fun h => (e.symm h) x.1, by
      intro h0
      obtain ⟨H, hH⟩ := exists_addMonoidHom_ne_zero x.2.1
      apply hH
      have h1 := congrFun h0 (e H)
      simpa using h1, by
      obtain ⟨V, hV, hV0, hc⟩ := exists_mem_of_isCurveRoot j hG hp x.2
      intro hbot
      apply hV0
      have hmem : (⟨V, hV⟩ : lieAlgebra G hG) ∈
          LieModule.weightSpace (lieAlgebra G hG) (fun h => (e.symm h) x.1) := by
        rw [hmemW]
        intro H
        rw [LinearEquiv.symm_apply_apply]
        exact hc H
      rw [hbot] at hmem
      exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hmem)⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have h' := congrArg Subtype.val h
      apply Subtype.ext
      apply eq_of_forall_addMonoidHom
      intro H
      have h1 := congrFun h' (e H)
      simpa [Φ] using h1
    · rintro ⟨α, hα0, hαn⟩
      obtain ⟨v, hv, hv0⟩ :=
        (Submodule.ne_bot_iff (LieModule.weightSpace (lieAlgebra G hG) α :
          Submodule ℂ (lieAlgebra G hG))).mp
          (fun h => hαn ((LieSubmodule.toSubmodule_inj _ _).mp h))
      have hc := (hmemW α v).mp hv
      have hV0 : (v : Mat) ≠ 0 := fun h => hv0 (Subtype.ext h)
      have hconj0 : conj p (v : Mat) ≠ 0 := fun h => hV0 (eq_zero_of_conj_eq_zero p h)
      obtain ⟨i, k, hik⟩ : ∃ i k, conj p (v : Mat) i k ≠ 0 := by
        by_contra h
        push Not at h
        exact hconj0 (Matrix.ext fun i k => h i k)
      have hαx : ∀ H, α (e H) = H (w i - w k) :=
        eq_of_commutator_torusLie (c := fun H => α (e H)) hc hik
      have hαeq : α = fun h => (e.symm h) (w i - w k) := by
        funext h
        conv_lhs => rw [← e.apply_symm_apply h]
        exact hαx _
      have hx0 : w i - w k ≠ 0 := by
        intro h0
        apply hα0
        rw [hαeq]
        funext h
        simp [h0]
      have hroot : IsCurveRoot G j (w i - w k) :=
        isCurveRoot_of_commutator j hG hp v.2 hV0 hx0 (fun H => by rw [hc H, hαx H])
      exact ⟨⟨_, hroot⟩, Subtype.ext hαeq.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective Φ hΦ)).symm

/-- The dimension of the Lie algebra of `G` is the rank of the lattice plus the number of root
weights, for a self-centralizing torus diagonalized with weights generating a free lattice. -/
theorem finrank_lieAlgebra_eq [Module.Free ℤ X] (hj : Function.Injective j)
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range)
    (hcent : G ⊓ Subgroup.centralizer (j.range : Set (GL (Fin n) ℂ)) = j.range)
    (hSG : j.range ≤ G) [LieAlgebra.HasCentralRadical ℂ (lieAlgebra G hG)] :
    Module.finrank ℂ (lieAlgebra G hG) =
      Module.finrank ℂ (X →+ ℂ) + Nat.card {x : X // IsCurveRoot G j x} := by
  have := isCartanSubalgebra j hG hp hS hcent hSG
  rw [Langlands.Algebra.HarishChandra.finrank_eq_finrank_cartan_add_card
      ((lieAlgebra j.range hS).comap (lieAlgebra G hG).incl),
    card_weights_eq_card_roots j hG hj hp hS hSG,
    (torusCartanEquiv j hG hj hp hS hSG).finrank_eq]

end Count

end Langlands.Group.DiagonalTorusLie
