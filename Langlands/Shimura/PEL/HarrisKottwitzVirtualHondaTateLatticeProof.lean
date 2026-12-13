import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLattice

/-! # The integral ordered norm of a virtual lattice -/

open NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open _root_.Polynomial

private theorem integral_of_lattice {J V : Type} [Field J] [Ring V] [Algebra J V]
    (O : Subring J) (Λ : Submodule O V) (hfg : Λ.FG)
    (hspan : Submodule.span J (Λ : Set V) = ⊤) (N : V) (hN : ∀ x ∈ Λ, x * N ∈ Λ) :
    ∃ q : Polynomial O, q.Monic ∧ q.eval₂ ((algebraMap J V).comp O.subtype) N = 0 := by
  let f : Module.End O Λ := ((LinearMap.mulRight J N).restrictScalars O).restrict hN
  let : Module.Finite O Λ := Module.Finite.iff_fg.mpr hfg
  obtain ⟨q, hq, hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero O f
  refine ⟨q, hq, ?_⟩
  let ι := (algebraMap J V).comp O.subtype
  have heval (x : Λ) (u : Polynomial O) :
      (aeval f u x).val = x.val * u.eval₂ ι N := by
    induction u using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb, eval₂_add, mul_add]
    | monomial i a =>
      have hp : ((f ^ i) x).val = x.val * N ^ i := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', Module.End.mul_apply]
          change ((f ^ i) x).val * N = _
          rw [ih, mul_assoc, pow_succ]
      rw [aeval_monomial, eval₂_monomial, Module.End.mul_apply]
      change a.val • ((f ^ i) x).val = x.val * (algebraMap J V a.val * N ^ i)
      rw [hp, Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc]
  have hann (x : V) (hx : x ∈ Submodule.span J (Λ : Set V)) : x * q.eval₂ ι N = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have h := heval ⟨x, hx⟩ q
      rw [hz] at h
      exact h.symm
    | zero => exact zero_mul _
    | add x y _ _ hx hy => rw [add_mul, hx, hy, zero_add]
    | smul a x _ hx => rw [smul_mul_assoc, hx, smul_zero]
  simpa only [one_mul] using hann 1 (by rw [hspan]; trivial)

private theorem iterate_preimage {V : Type} {S : Set V} {f : V → V}
    (h : S ⊆ f '' S) (i : ℕ) {y : V} (hy : y ∈ S) : ∃ x ∈ S, f^[i] x = y := by
  induction i generalizing y with
  | zero => exact ⟨_, hy, rfl⟩
  | succ i ih =>
    obtain ⟨z, hz, rfl⟩ := h hy
    obtain ⟨x, hx, rfl⟩ := ih hz
    exact ⟨x, hx, Function.iterate_succ_apply' f i x⟩

/-- The arithmetic operator recovers the inverse ordered norm over one
period, giving an integral equation on the full algebra. -/
theorem virtualLatticeNorm
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier) : VirtualLatticeNormStatement D U t := by
  let σ := U.frobenius.restrictScalars ℚ
  let Φ := virtualPhi U t.delta
  have iter (i : ℕ) (x : U.field.Carrier ⊗[ℚ] A) :
      Φ^[i] x * (t.norm σ i).val.1.val =
        AlgebraInvolution.changeCoefficients (σ ^ i).toAlgHom x := by
    induction i generalizing x with
    | zero =>
      rw [pow_zero]
      change x * 1 = AlgebraInvolution.changeCoefficients (AlgHom.id ℚ _) x
      rw [AlgebraInvolution.changeCoefficients_id, mul_one]; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply, KottwitzTriple.norm_succ]
      change Φ^[i] (Φ x) * ((t.norm σ i).val.1.val *
        AlgebraInvolution.changeCoefficients (σ ^ i).toAlgHom t.delta.val.1.val) = _
      rw [← mul_assoc, ih, ← map_mul]
      have cancel : Φ x * t.delta.val.1.val = AlgebraInvolution.changeCoefficients σ.toAlgHom x := by
        change _ * t.delta.val.1.inv * t.delta.val.1.val = _
        rw [mul_assoc, t.delta.val.1.inv_val, mul_one]
      rw [cancel, ← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, pow_succ]
      rfl
  have hs : σ ^ r = 1 := by
    ext x
    rw [AlgEquiv.coe_pow]
    change (⇑U.frobenius)^[r] x = x
    rw [← AlgEquiv.coe_pow, U.cyclic.pow_eq_one]
    rfl
  have period (x : U.field.Carrier ⊗[ℚ] A) : Φ^[r] x * (t.norm σ r).val.1.val = x := by
    rw [iter, hs]
    change AlgebraInvolution.changeCoefficients (AlgHom.id ℚ _) x = x
    rw [AlgebraInvolution.changeCoefficients_id]; rfl
  refine ⟨period, ?_⟩
  rintro ⟨Λ, hfg, hspan, hΛ⟩
  apply integral_of_lattice (virtualIntegers U) Λ hfg hspan
  intro y hy
  obtain ⟨x, hx, rfl⟩ := iterate_preimage hΛ r hy
  rw [period]
  exact hx

end Langlands.Shimura.PEL.KottwitzPointCount
