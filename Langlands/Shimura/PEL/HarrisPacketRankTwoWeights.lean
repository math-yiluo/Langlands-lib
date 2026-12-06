import Langlands.Algebra.LieCasimir
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The trace-zero Casimir and the two compact weight signs -/

noncomputable section

open Module
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.HarrisRankTwo

attribute [local instance 100] LieRing.ofAssociativeRing

section Casimir

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {h e f : L}

private theorem bracket_mul {R : Type*} [Ring R] (x y z : R) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [LieRing.of_associative_ring_bracket]
  noncomm_ring

/-- The quadratic Casimir of an `sl₂` factor, scaled to have top-weight value `m (m + 2)`. -/
def casimir (h e f : L) : UniversalEnvelopingAlgebra ℂ L :=
  let j := UniversalEnvelopingAlgebra.ι ℂ (L := L)
  j h * j h + (2 : ℂ) • (j e * j f + j f * j e)

/-- The Casimir is central when the rest of the Lie algebra commutes with the triple. -/
theorem casimir_mem_center (t : IsSl2Triple h e f)
    (hspan : ∀ X : L, ∃ (z : L) (a b c : ℂ),
      X = z + a • h + b • e + c • f ∧ ∀ Y : L, ⁅z, Y⁆ = 0) :
    casimir h e f ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) := by
  let j := UniversalEnvelopingAlgebra.ι ℂ (L := L)
  let Ω := casimir h e f
  have hbr (x : L) :
      ⁅j x, Ω⁆ =
        j ⁅x, h⁆ * j h + j h * j ⁅x, h⁆ +
          (2 : ℂ) • (j ⁅x, e⁆ * j f + j e * j ⁅x, f⁆ +
            (j ⁅x, f⁆ * j e + j f * j ⁅x, e⁆)) := by
    simp only [Ω, casimir, j, lie_add, lie_smul, bracket_mul, LieHom.map_lie]
  have heh : ⁅e, h⁆ = -((2 : ℂ) • e) := by
    rw [← lie_skew, t.lie_h_e_smul ℂ]
  have hfh : ⁅f, h⁆ = (2 : ℂ) • f := by
    rw [← lie_skew, t.lie_lie_smul_f ℂ, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, t.lie_e_f]
  have hH : ⁅j h, Ω⁆ = 0 := by
    rw [hbr, lie_self, t.lie_h_e_smul ℂ, t.lie_lie_smul_f ℂ]
    simp only [map_zero, zero_mul, mul_zero, zero_add, map_neg, map_smul,
      smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, add_neg_cancel, neg_add_cancel, smul_zero]
  have hE : ⁅j e, Ω⁆ = 0 := by
    rw [hbr, heh, lie_self, t.lie_e_f]
    simp only [map_zero, zero_mul, mul_zero, zero_add, add_zero, map_neg, map_smul,
      smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_add]
    abel
  have hF : ⁅j f, Ω⁆ = 0 := by
    rw [hbr, hfh, hfe, lie_self]
    simp only [map_zero, zero_mul, mul_zero, zero_add, add_zero, map_neg, map_smul,
      smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_add, smul_neg]
    abel
  have hx (x : L) : ⁅j x, Ω⁆ = 0 := by
    obtain ⟨z, a, b, c, rfl, hz⟩ := hspan x
    have hZ : ⁅j z, Ω⁆ = 0 := by simp [hbr, hz]
    simp [map_add, map_smul, add_lie, smul_lie, hZ, hH, hE, hF]
  rw [Subalgebra.mem_center_iff]
  intro u
  have hle : Algebra.adjoin ℂ (Set.range j) ≤ Subalgebra.centralizer ℂ {Ω} := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    exact (sub_eq_zero.mp (hx x)).symm
  have hu : u ∈ Subalgebra.centralizer ℂ {Ω} :=
    hle (by rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range (R := ℂ) (L := L)]; trivial)
  exact ((Subalgebra.mem_centralizer_iff ℂ).mp hu Ω (Set.mem_singleton _)).symm

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Evaluation of the quadratic expression in a Lie representation. -/
theorem lift_casimir (p : L →ₗ⁅ℂ⁆ Module.End ℂ M) :
    UniversalEnvelopingAlgebra.lift ℂ p (casimir h e f) =
      p h * p h + (2 : ℂ) • (p e * p f + p f * p e) := by
  simp only [casimir, map_add, map_mul, map_smul, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- A scalar trace-zero Casimir on a nonzero finite-dimensional module is nonnegative. -/
theorem casimir_scalar_nonneg [FiniteDimensional ℂ M] [Nontrivial M]
    (t : IsSl2Triple h e f) (p : L →ₗ⁅ℂ⁆ Module.End ℂ M) {c : ℂ}
    (hc : UniversalEnvelopingAlgebra.lift ℂ p (casimir h e f) = c • 1) : 0 ≤ c.re := by
  let : LieRingModule (Module.End ℂ M) M := LieRingModule.ofAssociativeModule
  let : LieModule ℂ (Module.End ℂ M) M := LieModule.ofAssociativeModule
  let : LieRingModule L M := LieRingModule.compLieHom M p
  let : LieModule ℂ L M := LieModule.compLieHom M p
  obtain ⟨m, x, hx, hp⟩ := t.exists_hasPrimitiveVectorWith (R := ℂ) (M := M)
  obtain ⟨k, rfl⟩ := hp.exists_nat
  have hh : p h x = (k : ℂ) • x := hp.lie_h
  have he : p e x = 0 := hp.lie_e
  have hef : p e (p f x) = p h x := by
    have hcomm := LinearMap.congr_fun (p.map_lie e f) x
    rw [t.lie_e_f, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, he, map_zero, sub_zero] at hcomm
    exact hcomm.symm
  rw [lift_casimir] at hc
  have hx' := LinearMap.congr_fun hc x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
    hef, he, map_zero, add_zero] at hx'
  rw [hh, map_smul, hh, smul_smul, smul_smul, ← add_smul] at hx'
  have hc' : (k : ℂ) * k + 2 * k = c := by
    have hh' : (((k : ℂ) * k + 2 * k) - c) • x = 0 := by rw [sub_smul, hx', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero_iff_left hx).mp hh')
  rw [← hc']
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  positivity

end Casimir

section Spectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H E F : Module.End ℂ V} {c : ℂ} {r : ℝ} {v : V}

/-- The Casimir and commutator express each root norm in terms of the Cartan weight. -/
theorem root_norms
    (hadj : ∀ x y, ⟪E x, y⟫_ℂ = -⟪x, F y⟫_ℂ)
    (hcomm : E * F - F * E = H)
    (hcas : H * H + (2 : ℂ) • (E * F + F * E) = c • 1)
    (hw : H v = (r : ℂ) • v) :
    4 * ‖E v‖ ^ 2 = (r ^ 2 + 2 * r - c.re) * ‖v‖ ^ 2 ∧
      4 * ‖F v‖ ^ 2 = (r ^ 2 - 2 * r - c.re) * ‖v‖ ^ 2 := by
  have hadj' (x y : V) : ⟪F x, y⟫_ℂ = -⟪x, E y⟫_ℂ := by
    have hxy : ⟪E y, x⟫_ℂ = -⟪y, F x⟫_ℂ := hadj y x
    have hcxy : ⟪x, E y⟫_ℂ = -⟪F x, y⟫_ℂ := by
      simpa only [map_neg, inner_conj_symm] using congrArg (starRingEnd ℂ) hxy
    simpa only [neg_neg] using (congrArg Neg.neg hcxy).symm
  have hre (x : V) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have him (x : V) : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  have hf : (⟪v, E (F v)⟫_ℂ).re = -‖F v‖ ^ 2 := by
    have h := congrArg Complex.re (hadj' v (F v))
    rw [Complex.neg_re, hre] at h
    linarith
  have he : (⟪v, F (E v)⟫_ℂ).re = -‖E v‖ ^ 2 := by
    have h := congrArg Complex.re (hadj v (E v))
    rw [Complex.neg_re, hre] at h
    linarith
  have hh : H (H v) = ((r ^ 2 : ℝ) : ℂ) • v := by
    rw [hw, map_smul, hw, smul_smul, Complex.ofReal_pow, pow_two]
  have h₁ := congrArg (fun A : Module.End ℂ V => (⟪v, A v⟫_ℂ).re) hcomm
  have h₂ := congrArg (fun A : Module.End ℂ V => (⟪v, A v⟫_ℂ).re) hcas
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply] at h₁ h₂
  rw [hw] at h₁
  rw [hh] at h₂
  simp only [inner_add_right, inner_sub_right, inner_smul_right,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, sub_zero, hre, him, hf, he] at h₁ h₂
  constructor
  · linear_combination 2 * h₁ - h₂
  · linear_combination -2 * h₁ - h₂

omit [InnerProductSpace ℂ V] in
/-- A nonpositive factor in either root norm identity forces the root vector to vanish. -/
theorem root_eq_zero {x : V} {d : ℝ} (hd : d ≤ 0)
    (hx : 4 * ‖x‖ ^ 2 = d * ‖v‖ ^ 2) : x = 0 := by
  have h : 4 * ‖x‖ ^ 2 ≤ 0 :=
    hx.trans_le (mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _))
  have hz : ‖x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hprod : ‖x‖ * ‖x‖ = 0 := by simpa only [pow_two] using hz
  rcases mul_eq_zero.mp hprod with h | h <;> exact norm_eq_zero.mp h

/-- If the commutator with `H` scales an operator, that operator shifts the weight. -/
theorem weight_shift {R : Module.End ℂ V} {d : ℝ}
    (h : H * R - R * H = (d : ℂ) • R) (hv : H v = (r : ℂ) • v) :
    H (R v) = ((r + d : ℝ) : ℂ) • R v := by
  have hh := LinearMap.congr_fun h v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hv, map_smul] at hh
  rw [Complex.ofReal_add, add_smul, add_comm, ← hh, sub_add_cancel]

/-- The sum of the Cartan eigenspaces whose real weights satisfy a given predicate. -/
def weightSpan (H : Module.End ℂ V) (p : ℝ → Prop) : Submodule ℂ V :=
  ⨆ r : {r : ℝ // p r}, Module.End.eigenspace H (r.val : ℂ)

theorem mem_weightSpan {p : ℝ → Prop} (hr : p r) (hv : H v = (r : ℂ) • v) :
    v ∈ weightSpan H p :=
  le_iSup (fun r : {r : ℝ // p r} => Module.End.eigenspace H (r.val : ℂ)) ⟨r, hr⟩
    (Module.End.mem_eigenspace_iff.mpr hv)

theorem mapsTo_weightSpan {R : Module.End ℂ V} {p q : ℝ → Prop}
    (h : ∀ r : ℝ, p r → ∀ v : V, H v = (r : ℂ) • v → R v ∈ weightSpan H q) :
    ∀ v ∈ weightSpan H p, R v ∈ weightSpan H q := by
  change weightSpan H p ≤ (weightSpan H q).comap R
  exact iSup_le fun r x hx => h r.val r.property x (Module.End.mem_eigenspace_iff.mp hx)

theorem weightSpan_le_orthogonal (hH : H.IsSymmetric) {p q : ℝ → Prop}
    (hpq : ∀ r : ℝ, p r → ¬ q r) : weightSpan H p ≤ (weightSpan H q)ᗮ := by
  unfold weightSpan
  rw [← Submodule.iInf_orthogonal]
  refine le_iInf fun s => iSup_le fun r x hx y hy => ?_
  have hne : (s.val : ℂ) ≠ (r.val : ℂ) := by
    intro he
    have he' := Complex.ofReal_injective he
    exact hpq r.val r.property (he' ▸ s.property)
  exact hH.orthogonalFamily_eigenspaces hne ⟨y, hy⟩ ⟨x, hx⟩

theorem disjoint_weightSpan (hH : H.IsSymmetric) {p q : ℝ → Prop}
    (hpq : ∀ r : ℝ, p r → ¬ q r) : Disjoint (weightSpan H p) (weightSpan H q) :=
  ((weightSpan H q).orthogonal_disjoint.mono_right (weightSpan_le_orthogonal hH hpq)).symm

/-- A nonzero finite-dimensional invariant subspace of a symmetric Cartan
operator contains a nonzero real-weight vector. -/
theorem exists_weight_vector (hH : H.IsSymmetric) (S : Submodule ℂ V)
    [FiniteDimensional ℂ S] (hne : S ≠ ⊥) (hS : ∀ x ∈ S, H x ∈ S) :
    ∃ r : ℝ, ∃ x ∈ S, x ≠ 0 ∧ H x = (r : ℂ) • x := by
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  let Hₛ : Module.End ℂ S := H.restrict hS
  have hHₛ : Hₛ.IsSymmetric := hH.restrict_invariant hS
  let i : Fin (finrank ℂ S) := ⟨0, Module.finrank_pos⟩
  let x := hHₛ.eigenvectorBasis rfl i
  have hxe : Hₛ x = (hHₛ.eigenvalues rfl i : ℂ) • x := hHₛ.apply_eigenvectorBasis rfl i
  refine ⟨hHₛ.eigenvalues rfl i, x.val, x.prop, ?_, congrArg Subtype.val hxe⟩
  intro hx
  have hxn : ‖x‖ = 1 := hHₛ.eigenvectorBasis rfl |>.orthonormal.norm_eq_one i
  rw [show x = 0 from Subtype.ext hx, norm_zero] at hxn
  exact zero_ne_one hxn

end Spectrum

end Langlands.Shimura.HarrisRankTwo
