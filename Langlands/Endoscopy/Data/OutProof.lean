import Langlands.Endoscopy.Data.OutReduction
import Langlands.Endoscopy.Data.OutFiniteOrder
import Langlands.Endoscopy.Data.OutComplexLie
import Langlands.Endoscopy.Data.OutUnitaryConnected
import Langlands.Endoscopy.Data.OutNormalizerUnitary
import Langlands.Endoscopy.Data.StandardOutKernel.EllipticCompact

/-! # Proof of the kernel of `Aut(G') → Out(G')` for reductive matrix models -/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

namespace Langlands.Endoscopy.Data

open OutKernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

universe u

/-- A Zariski closed dual group is cut out by polynomials in the matrix entries, hence is
polynomially defined in the sense of `IsPolynomiallyDefined`. -/
theorem isPolynomiallyDefined_dual {W : Type u} [Group W] {L : MatrixLGroup W}
    (hL : L.Algebraic) : IsPolynomiallyDefined L.dual := by
  classical
  let f : Fin L.n × Fin L.n → Coordinate (Fin L.n) := fun ij => Coordinate.entry ij.1 ij.2
  have key : ∀ (x : ComplexGL L.n) (p : MvPolynomial (Fin L.n × Fin L.n) ℂ),
      MvPolynomial.eval (values x) (MvPolynomial.rename f p) =
        MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p := by
    intro x p
    rw [MvPolynomial.eval_rename]
    rfl
  refine ⟨{q | ∃ p : MvPolynomial (Fin L.n × Fin L.n) ℂ,
      (∀ y ∈ L.dual, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) ∧
        q = MvPolynomial.rename f p}, fun g => ⟨?_, ?_⟩⟩
  · rintro hg q ⟨p, hp, rfl⟩
    rw [key]
    exact hp g hg
  · intro h
    exact hL g fun p hp => by
      rw [← key]
      exact h _ ⟨p, hp, rfl⟩

variable {W : Type u} [Group W] [TopologicalSpace W]

omit [TopologicalSpace W] in
/-- Conjugation by the twist preserves the dual group. -/
theorem twist_conj_mem_dual {L : TwistedMatrixLGroup W} {g : ComplexGL L.n}
    (hg : g ∈ L.dual) : L.twist * g * L.twist⁻¹ ∈ L.dual := by
  have h := L.twist_conj (g, 1) hg
  have e : ((L.twist, (1 : W)) * (g, 1) * (L.twist, (1 : W))⁻¹ : ComplexGL L.n × W) =
      (L.twist * g * L.twist⁻¹, 1) := by
    simp
  rw [e] at h
  exact h

/-- Conjugation by `s̃ ∈ Ĝθ̂` preserves the dual group. -/
theorem EndoscopicDatum.s_conj_mem_dual {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    (D : EndoscopicDatum L a) {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    D.s * g * D.s⁻¹ ∈ L.dual := by
  have e : D.s * g * D.s⁻¹ =
      (D.s * L.twist⁻¹) * (L.twist * g * L.twist⁻¹) * (D.s * L.twist⁻¹)⁻¹ := by group
  rw [e]
  exact L.dual.mul_mem (L.dual.mul_mem D.s_mem (twist_conj_mem_dual hg)) (L.dual.inv_mem D.s_mem)

private lemma commute_of_conjLin_eq {n : ℕ} {d : GL (Fin n) ℂ}
    {Y : Matrix (Fin n) (Fin n) ℂ} (h : conjLin d Y = Y) : Commute Y (d : Matrix (Fin n) (Fin n) ℂ) := by
  rw [conjLin_apply] at h
  unfold Commute SemiconjBy
  conv_lhs => rw [← h]
  rw [mul_assoc, Units.inv_mul, mul_one]

/-- **Kottwitz–Shelstad §2.1, pp. 18–19.** For a reductive matrix model the kernel of
`Aut(G') → Out(G')` is `Ĝ' · (Z(Ĝ) ∩ Aut(G'))`. -/
theorem outKernel_eq : OutKernelStatement.{u} := by
  intro W _ _ L a D hL
  apply D.outKernel_eq_of_centralizer
  intro c hc hcD z hz hcs
  have hGc : IsClosed (L.dual : Set (ComplexGL L.n)) := StandardOutKernel.isClosed_dual hL.1
  have hGP : IsPolynomiallyDefined L.dual := isPolynomiallyDefined_dual hL.1
  have hGconn : IsConnected (L.dual : Set (ComplexGL L.n)) := L.connected
  have hGs : ∀ g ∈ L.dual, star g ∈ L.dual := by
    intro g hg
    obtain ⟨h, hh, he⟩ := hL.2 g hg
    have e : star g = h := Units.ext (by rw [he, Units.coe_star, Matrix.star_eq_conjTranspose])
    rw [e]
    exact hh
  have hKconn : IsConnected ((L.dual ⊓ unitaryUnits L.n : Subgroup (ComplexGL L.n)) :
      Set (ComplexGL L.n)) := by
    have h := isConnected_dual_unitary L.toMatrixLGroup hL
    have e : ((L.dual ⊓ unitaryUnits L.n : Subgroup (ComplexGL L.n)) : Set (ComplexGL L.n)) =
        {g | g ∈ L.dual ∧ (g : Matrix (Fin L.n) (Fin L.n) ℂ) ∈
          Matrix.unitaryGroup (Fin L.n) ℂ} := by
      ext g
      rw [SetLike.mem_coe, Subgroup.mem_inf, mem_unitaryUnits]
      rfl
    rw [e]
    exact h
  have hGi : ∀ X ∈ lieSubmodule L.dual hGc, Complex.I • X ∈ lieSubmodule L.dual hGc :=
    fun X hX => smul_I_mem_lieSubmodule L.dual hGP hGc X hX
  have hsG : ∀ g ∈ L.dual, D.s * g * D.s⁻¹ ∈ L.dual := fun g hg => D.s_conj_mem_dual hg
  have hz' : ∀ g ∈ L.dual, Commute (g : Matrix (Fin L.n) (Fin L.n) ℂ)
      (z : Matrix (Fin L.n) (Fin L.n) ℂ) := fun g hg =>
    units_commute_iff.1 (Subgroup.mem_centralizer_iff.1 hz.2 g hg)
  -- Step A: a finite-order replacement `d₀` of `s̃`.
  obtain ⟨d₀, m, hm, hdm, ⟨N, a', hd₀⟩, hcomm₀⟩ := exists_finiteOrder_replacement D.semisimple
  have hsL : ∀ X ∈ lieSubmodule L.dual hGc, conjLin D.s X ∈ lieSubmodule L.dual hGc :=
    fun X hX => conjLin_mem_lieSubmodule hGc hsG hX
  have hd₀L : ∀ X ∈ lieSubmodule L.dual hGc, conjLin d₀ X ∈ lieSubmodule L.dual hGc :=
    fun X hX => conjLin_mem_of_sum hGi hsL hd₀ hX
  have hd₀G : ∀ g ∈ L.dual, d₀ * g * d₀⁻¹ ∈ L.dual := fun g hg =>
    conj_mem_of_conjLin_mem hGc hGconn hd₀L hg
  obtain ⟨hw, hwc⟩ := commutator_central hGc hGconn hGi hsG hd₀ hm hdm hc hz' hcs
  -- Step B: conjugate `d₀` into the unitary group by an element normalizing `Ĝ`.
  obtain ⟨b, hbG, hbG', hbu⟩ := exists_normalizer_conj_unitary L.dual hGc hGP hGs hm hdm hd₀G
  set d := b⁻¹ * d₀ * b with hd_def
  have hd : d ∈ unitaryUnits L.n := mem_unitaryUnits.2 hbu
  have hdm' : d ^ m = 1 := by
    have e : d = b⁻¹ * d₀ * b⁻¹⁻¹ := by rw [inv_inv]
    rw [e, conj_pow, hdm, mul_one, mul_inv_cancel]
  have hdG : ∀ g ∈ L.dual, d * g * d⁻¹ ∈ L.dual := by
    intro g hg
    have e : d * g * d⁻¹ = b⁻¹ * (d₀ * (b * g * b⁻¹) * d₀⁻¹) * b := by
      simp only [hd_def]
      group
    rw [e]
    exact hbG' _ (hd₀G _ (hbG _ hg))
  let G' : Subgroup (ComplexGL L.n) := D.dual.comap (MulAut.conj b).toMonoidHom
  have hmemG' : ∀ y, y ∈ G' ↔ b * y * b⁻¹ ∈ D.dual := fun y => Iff.rfl
  have hG' : ∀ X ∈ lieSubmodule L.dual hGc, conjLin d X = X →
      expUnit (Matrix (Fin L.n) (Fin L.n) ℂ) X ∈ G' := by
    intro X hX hXd
    rw [hmemG', ← expUnit_conjLin]
    have hY : conjLin b X ∈ lieSubmodule L.dual hGc := conjLin_mem_lieSubmodule hGc hbG hX
    have hYd : conjLin d₀ (conjLin b X) = conjLin b X := by
      have e : d₀ * b = b * d := by
        simp only [hd_def]
        group
      rw [← conjLin_mul_left, e, conjLin_mul_left, hXd]
    have hpath : ∀ t : ℝ, expUnit (Matrix (Fin L.n) (Fin L.n) ℂ) (t • conjLin b X) ∈
        {g | g ∈ L.dual ∧ D.s * g = g * D.s} := by
      intro t
      refine ⟨(mem_lieSubmodule hGc).1 hY t, ?_⟩
      have h1 : conjLin d₀ (t • conjLin b X) = t • conjLin b X := by rw [map_smul, hYd]
      have h2 := hcomm₀ _ (commute_of_conjLin_eq h1)
      have h3 : conjLin D.s (t • conjLin b X) = t • conjLin b X := by
        rw [conjLin_apply, ← h2.eq, mul_assoc, Units.mul_inv, mul_one]
      have h4 := expUnit_conjLin D.s (t • conjLin b X)
      rw [h3] at h4
      exact mul_inv_eq_iff_eq_mul.1 h4.symm
    rw [D.mem_dual_iff]
    have hconn : IsPreconnected
        (Set.range fun t : ℝ => expUnit (Matrix (Fin L.n) (Fin L.n) ℂ) (t • conjLin b X)) :=
      isPreconnected_range
        ((continuous_expUnit (𝔸 := Matrix (Fin L.n) (Fin L.n) ℂ)).comp
          (continuous_id.smul continuous_const))
    have h0 : (1 : ComplexGL L.n) ∈
        Set.range fun t : ℝ => expUnit (Matrix (Fin L.n) (Fin L.n) ℂ) (t • conjLin b X) :=
      ⟨0, by beta_reduce; rw [zero_smul]; exact Units.ext (by simp)⟩
    refine hconn.subset_connectedComponentIn h0 ?_ ⟨1, by beta_reduce; rw [one_smul]⟩
    rintro _ ⟨t, rfl⟩
    exact hpath t
  -- The conjugated element `c' = b⁻¹ c b` satisfies the hypotheses of the matrix core.
  set c' := b⁻¹ * c * b with hc'_def
  have hc' : c' ∈ L.dual := hbG' c hc
  have hcG' : ∀ y ∈ G', c' * y = y * c' := by
    intro y hy
    have e := hcD _ ((hmemG' y).1 hy)
    calc c' * y = b⁻¹ * (c * (b * y * b⁻¹)) * b := by simp only [hc'_def]; group
      _ = b⁻¹ * ((b * y * b⁻¹) * c) * b := by rw [e]
      _ = y * c' := by simp only [hc'_def]; group
  have hw_eq : c' * d * c'⁻¹ * d⁻¹ = b⁻¹ * (c * d₀ * c⁻¹ * d₀⁻¹) * b := by
    simp only [hc'_def, hd_def]
    group
  have hz₁ : c' * d * c'⁻¹ * d⁻¹ ∈ L.dual := by
    rw [hw_eq]
    exact hbG' _ hw
  have hzc₁ : ∀ g ∈ L.dual, Commute (c' * d * c'⁻¹ * d⁻¹) g := by
    intro g hg
    have e := (hwc _ (hbG g hg)).eq
    rw [hw_eq]
    show _ * g = g * _
    calc b⁻¹ * (c * d₀ * c⁻¹ * d₀⁻¹) * b * g =
          b⁻¹ * ((c * d₀ * c⁻¹ * d₀⁻¹) * (b * g * b⁻¹)) * b := by group
      _ = b⁻¹ * ((b * g * b⁻¹) * (c * d₀ * c⁻¹ * d₀⁻¹)) * b := by rw [e]
      _ = g * (b⁻¹ * (c * d₀ * c⁻¹ * d₀⁻¹) * b) := by group
  obtain ⟨g', hg'G', hgc, hgcen⟩ := exists_mem_inv_mul_central hGP hGc hGconn hGs hKconn hGi
    hd hm hdm' hdG G' hG' hc' hcG' hz₁ hzc₁
  refine ⟨b * g' * b⁻¹, (hmemG' g').1 hg'G', ?_⟩
  have e : (b * g' * b⁻¹)⁻¹ * c = b * (g'⁻¹ * c') * b⁻¹ := by
    simp only [hc'_def]
    group
  rw [e]
  refine ⟨hbG _ hgc, Subgroup.mem_centralizer_iff.2 fun y hy => ?_⟩
  have e2 := (hgcen _ (hbG' y hy)).eq
  calc y * (b * (g'⁻¹ * c') * b⁻¹) = b * ((b⁻¹ * y * b) * (g'⁻¹ * c')) * b⁻¹ := by group
    _ = b * ((g'⁻¹ * c') * (b⁻¹ * y * b)) * b⁻¹ := by rw [e2]
    _ = b * (g'⁻¹ * c') * b⁻¹ * y := by group

end Langlands.Endoscopy.Data
