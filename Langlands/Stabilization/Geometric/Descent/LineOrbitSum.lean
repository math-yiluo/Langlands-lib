import Langlands.Stabilization.Geometric.Descent.ConjugateLines
import Langlands.Stabilization.Geometric.Descent.OrbitalLines
import Langlands.Stabilization.Geometric.Descent.RationalOrbitSum
import Langlands.Stabilization.Geometric.Descent.RescaleCoefficients

/-! # Ordinary rational orbit sums in the original unipotent coordinates -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary)

/-- Scalar of the transported vector relative to the chosen ambient vector,
extended by zero off its line. -/
def lineScalar (V : T.space →ₗ[ℂ] ℂ) (b : ↥(D.ΓunipAt k)) : ℂ :=
  if h : ∃ z : ℂˣ, R.ordinary b = (z : ℂ) • V then h.choose.val else 0

/-- The rational component denominator and the unipotent sum before the
ellipticity and level indicator is applied. -/
def lineOrbitSum (i : Q.Index) (t : (Q.component i).points)
    (V : T.space →ₗ[ℂ] ℂ) (f : D.Γ → ℂ) : ℂ :=
  (Nat.card (RationalComponents (Q.component i).reductive t) : ℂ)⁻¹ *
    ∑ᶠ b : ↥(D.ΓunipAt k), R.lineScalar V b * f b.val

theorem lineScalar_independent (R' : J.GermTransport A D .ordinary)
    (V : T.space →ₗ[ℂ] ℂ) : R.lineScalar V = R'.lineScalar V := by
  have he : R.ordinary = R'.ordinary := funext fun _ => R.independent _ R'
  funext b
  unfold lineScalar
  simp only [he]

theorem lineOrbitSum_independent (R' : J.GermTransport A D .ordinary)
    (i : Q.Index) (t : (Q.component i).points) (V : T.space →ₗ[ℂ] ℂ) (f : D.Γ → ℂ) :
    R.lineOrbitSum i t V f = R'.lineOrbitSum i t V f := by
  unfold lineOrbitSum
  rw [R.lineScalar_independent R']

theorem lineOrbitSum_zero (i : Q.Index) (t : (Q.component i).points)
    (V : T.space →ₗ[ℂ] ℂ) (f : D.Γ → ℂ)
    (hn : ∀ z : ℂˣ, (z : ℂ) • V ∉ Set.range R.ordinary) :
    R.lineOrbitSum i t V f = 0 := by
  have h (b : ↥(D.ΓunipAt k)) : R.lineScalar V b = 0 :=
    dite_eq_right fun ⟨z, he⟩ => hn z ⟨b, he⟩
  simp [lineOrbitSum, h]

variable {R} {s : D.Γ → ℂˣ} {V : T.space →ₗ[ℂ] ℂ}
    {a : ↥(D.ΓunipAt k)} {z : ℂˣ}
    (hs : D.FixesRegular s)
    (hc : ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k))
    (he : (R.rescaleDescendant hs).ordinary a = (z : ℂ) • V)

include hc he in
theorem lineScalar_apply (b : ↥(D.ΓunipAt k)) :
    R.lineScalar V b =
      if b ∈ d.invariantOrbit (D.rescale s) a then (z : ℂ) * ((s b.val)⁻¹ : ℂˣ).val else 0 := by
  let P := R.rescaleDescendant hs
  have hm (t : ℂˣ) (ht : R.ordinary b = (t : ℂ) • V) :
      b ∈ d.invariantOrbit (D.rescale s) a ∧ s b.val * t = z := by
    have hb : P.ordinary b = ((s b.val * t : ℂˣ) : ℂ) • V := by
      rw [show P.ordinary b = _ from R.rescaleDescendant_apply hs b, ht, Units.val_mul, mul_smul]
    have hz := P.line_unique hc (f := V) (z := s b.val * t) (t := z) ⟨b, hb⟩ ⟨a, he⟩
    rw [hz] at hb
    exact ⟨(P.ordinary_eq_iff hc b a).mp (hb.trans he.symm), hz⟩
  unfold lineScalar
  split
  next h =>
    obtain ⟨hb, hz⟩ := hm h.choose h.choose_spec
    rw [ite_eq_left hb, ← hz, ← Units.val_mul, mul_comm (s b.val), mul_inv_cancel_right]
  next h =>
    refine (ite_eq_right ?_).symm
    intro hb
    have ht := ((P.ordinary_eq_iff hc b a).mpr hb).trans he
    rw [show P.ordinary b = _ from R.rescaleDescendant_apply hs b] at ht
    apply h
    refine ⟨(s b.val)⁻¹ * z, ?_⟩
    rw [Units.val_mul, mul_smul, ← ht, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]

include hc he in
theorem lineScalar_support :
    Function.support (R.lineScalar V) = d.invariantOrbit (D.rescale s) a := by
  ext b
  rw [Function.mem_support, lineScalar_apply hs hc he]
  split
  · exact iff_of_true (mul_ne_zero z.ne_zero (Units.ne_zero _)) (by assumption)
  · exact iff_of_false (not_not.mpr rfl) (by assumption)

theorem ConjugateLines.finite (h : R.ConjugateLines) (V : T.space →ₗ[ℂ] ℂ) :
    (Function.support (R.lineScalar V)).Finite := by
  obtain ⟨s, _, hs, hc⟩ := h.normalize
  by_cases hn : (Function.support (R.lineScalar V)).Nonempty
  · obtain ⟨a, ha⟩ := hn
    rw [Function.mem_support, lineScalar] at ha
    split at ha
    next he =>
      obtain ⟨t, ht⟩ := he
      have ha' : (R.rescaleDescendant hs).ordinary a = ((s a.val * t : ℂˣ) : ℂ) • V := by
        rw [R.rescaleDescendant_apply, ht, Units.val_mul, mul_smul]
      rw [lineScalar_support hs hc ha']
      exact d.invariantOrbit_finite hc _
    next => exact (ha rfl).elim
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.finite_empty

include hc he in
theorem lineOrbitSum_eq (i : Q.Index) (t : (Q.component i).points)
    (f f' : D.Γ → ℂ) (hf : ∀ b, f' b = ((s b)⁻¹ : ℂˣ).val * f b) :
    R.lineOrbitSum i t V f = (z : ℂ) * d.normalizedRationalOrbit i t hc f' a := by
  have hl : (d.invariantOrbit (D.rescale s) a : Set ↥(D.ΓunipAt k)).Finite :=
    d.invariantOrbit_finite hc a
  let B : Finset ↥(D.ΓunipAt k) := hl.toFinset
  have hmem (b : ↥(D.ΓunipAt k)) : b ∈ B ↔ b ∈ d.invariantOrbit (D.rescale s) a :=
    hl.mem_toFinset
  have hsub : Function.support (fun b => R.lineScalar V b * f b.val) ⊆
      (B : Set ↥(D.ΓunipAt k)) := by
    intro b hb
    apply (hmem b).mpr
    rw [← lineScalar_support hs hc he]
    intro heq
    apply hb
    change R.lineScalar V b * f b.val = 0
    rw [show R.lineScalar V b = 0 from heq, zero_mul]
  unfold lineOrbitSum LocalDescendant.normalizedRationalOrbit LocalDescendant.invariantOrbitSum
  rw [finsum_eq_sum_of_support_subset _ hsub, mul_left_comm (z : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [lineScalar_apply hs hc he, ite_eq_left ((hmem b).mp hb), hf, mul_assoc]

include hc he in
theorem lineOrbitSum_coefficients (i : Q.Index) (t : (Q.component i).points)
    (C : CoefficientFamilies.{u,v,w,r} D) :
    R.lineOrbitSum i t V C.aEll =
      (z : ℂ) * d.normalizedRationalOrbit i t hc (C.rescale s).aEll a ∧
    R.lineOrbitSum i t V C.aEndEll =
      (z : ℂ) * d.normalizedRationalOrbit i t hc (C.rescale s).aEndEll a :=
  ⟨lineOrbitSum_eq hs hc he i t _ _ (C.rescale_aEll s),
    lineOrbitSum_eq hs hc he i t _ _ (C.rescale_aEndEll s)⟩

end Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport
