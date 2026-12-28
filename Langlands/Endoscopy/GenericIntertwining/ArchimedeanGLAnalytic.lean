import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLRay
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLPairing
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof
import Langlands.Representation.Archimedean.PrincipalSeriesMatrixCoefficientAnalytic

/-! # Analytic transfer along diagonal subgroups of GL -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open MeasureTheory
open scoped Matrix.Norms.Operator InnerProductSpace TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- An analytic family of coefficients indexed by vectors, differentiated
by applying `D` to the vector. -/
def IsAnalyticCoefficientFamily {V : Type*} (D : V → V) (f : V → ℝ → ℂ) : Prop :=
  ∀ v t, AnalyticAt ℝ (f v) t ∧ HasDerivAt (f v) (f (D v) t) t

theorem IsAnalyticCoefficientFamily.ext {V : Type*} {D : V → V} {f g : V → ℝ → ℂ}
    (hf : IsAnalyticCoefficientFamily D f) (hg : IsAnalyticCoefficientFamily D g)
    (h : ∀ v, f v 0 = g v 0) : f = g := by
  have hd (v : V) : deriv (f v - g v) = f (D v) - g (D v) :=
    funext fun t => ((hf v t).2.sub (hg v t).2).deriv
  have hj (j : ℕ) (v : V) : iteratedDeriv j (f v - g v) 0 = 0 := by
    induction j generalizing v with
    | zero => rw [iteratedDeriv_zero, Pi.sub_apply, h, sub_self]
    | succ j ih => rw [iteratedDeriv_succ', hd, ih]
  funext v
  apply sub_eq_zero.mp
  exact MatrixCoefficientAnalytic.eq_zero_of_iteratedDeriv_eq_zero
    (fun t _ => (hf v t).1.sub (hg v t).1) (fun j => hj j v)

variable {F : Type} [RCLike F] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) F
local notation "K" => unitaryCompact F n

theorem diagonalRay_neg (F : Type) [RCLike F] (d : Fin n → ℝ) (t : ℝ) :
    diagonalRay F d (-t) = (diagonalRay F d t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, diagonalRay_val, diagonalRay_val, Matrix.diagonal_mul_diagonal]
  simp [← RCLike.ofReal_mul, ← Real.exp_add]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
    (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F))
    (hU : R.toUnits = MonoidHom.id _) (hd : ∀ X, R.dagger X = star X)
    (hR : R.IsInnerType) (hK : R.maximalCompact = unitaryCompact F n)
    {π : HilbertRepresentation.{0,w} (GeneralLinear n F)}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    {b : Block F n} (T : BlockEmbedding π b)

include R hU hd hR hK hi hu in
/-- The infinitesimal action of a real diagonal matrix differentiates the
coefficient on its full one-parameter subgroup. -/
theorem BlockEmbedding.analytic_family (d : Fin n → ℝ) (x : π.Space) :
    IsAnalyticCoefficientFamily (b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] realDiagonal F n d))
      (fun v t => ⟪x, π.action (diagonalRay F d t) (T.toLinearMap v)⟫_ℂ) := by
  let X : R.lieAlgebra := ⟨realDiagonal F n d, (diagonalPair R hU hd).splitPart_le
    (diagonalVector R hU hd d).property⟩
  have he (t : ℝ) : R.exp (t • X) = diagonalRay F d t :=
    splitPartExp_diagonalVector R hU hd d t
  have ha : IsAdmissibleLC π.toFrechet.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary π hi hu
  obtain ⟨_, hZ⟩ := irreducibleAdmissibleCharacters M (GeneralLinear n F) R π.toFrechet hi ha
  obtain ⟨ρ, dπ, hHC⟩ := harishChandraModuleExists M (GeneralLinear n F) R π.toFrechet
  let W := harishChandraSpace R π.toFrechet
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ x
  intro v t
  let y : W := ⟨T.toLinearMap v, by
    rw [show W = _ from harishChandraSpace_eq_smoothFinite R hK π ha]
    exact T.mem v⟩
  have hy := isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ ((hZ ρ dπ hHC).1 hR) y
  have hdπ (Z : R.lieAlgebra) (u : W) (_ : u ∈ (⊤ : Submodule ℂ W)) :
      HasLieDerivativeFrechet R π.toFrechet Z (W.subtype u)
        (W.subtype (dπ ((1 : ℂ) ⊗ₜ[ℝ] Z) u)) :=
    RealReductiveGroup.hasLieDerivativeFrechet_dπ hHC Z u
  constructor
  · have han := RealReductiveGroup.analyticAt_mul_exp_smul_of_hasLieDerivative
      hHC.2.2 ⊤ (fun _ _ _ => trivial) W.subtype hdπ (v := y) trivial hy ℓ 1 X t
    simp only [one_mul, he] at han
    exact han
  · have hder := RealReductiveGroup.hasDerivAt_coeff_mul_exp_smul ℓ 1 (hdπ X y trivial) t
    simp only [one_mul, he, Submodule.subtype_apply, hHC.2.1] at hder
    rw [lieDerivativeFrechet_eq_matrix R hU π X (v := y.val) (T.mem v).1] at hder
    simp only [T.mapLie]
    exact hder

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hb : IsAdmissibleGKModule b.gkRep) (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) F) V)
    (p : V →ₗ[ℂ] b.KFinite) (hp : ∀ k v, p (ρ k v) = b.gkRep k (p v))
    (hs : Function.Surjective p) {d : Fin n → ℝ} {D : V → V}
    (hD : ∀ v, p (D v) = b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] realDiagonal F n d) (p v))
    {l : Module.Dual ℂ V} (hl : FiniteVectors.IsFiniteVector ρ.dual l)
    (hk : ∀ v ∈ LinearMap.ker p, l v = 0)
    {f : V → ℝ → ℂ} (hf : IsAnalyticCoefficientFamily D f)
    (h0 : ∀ v, f v 0 = l v)

include R hU hd hR hK π hi hu b T hb ρ p hp hs d D hD l hl hk f hf h0

/-- A compact-finite functional descending to a Hilbert quotient represents
the whole analytic coefficient family, with one common left vector. -/
theorem BlockEmbedding.exists_eq_hilbert :
    ∃ x : b.KFinite, ∀ v t, f v t =
      ⟪T.toLinearMap x, π.action (diagonalRay F d t) (T.toLinearMap (p v))⟫_ℂ := by
  obtain ⟨x, hx⟩ := T.exists_inner_of_quotient hu hb ρ p hp hs hl hk
  let g (v : V) (t : ℝ) :=
    ⟪T.toLinearMap x, π.action (diagonalRay F d t) (T.toLinearMap (p v))⟫_ℂ
  have hg : IsAnalyticCoefficientFamily D g := by
    intro v t
    unfold g
    rw [hD]
    exact T.analytic_family R hU hd hR hK hi hu d (T.toLinearMap x) (p v) t
  have he : f = g := hf.ext hg fun v => by
    unfold g diagonalRay
    rw [h0, generalLinearRealExp_zero, map_one, one_apply_eq_self, hx]
  exact ⟨x, fun v t => congrFun (congrFun he v) t⟩

/-- Rate test on the standard side. The argument `-t` accounts for moving
the translate from the dual vector to the standard vector in a pairing. -/
theorem BlockEmbedding.tempered_quotient_rate
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered R π μ)
    (v : V) {s : ℝ} (h : HasExponentialLowerBound (fun t => f v (-t)) s) :
    s ≤ -((Module.finrank ℝ F : ℝ) * diagonalRho d) := by
  obtain ⟨x, hx⟩ := T.exists_eq_hilbert R hU hd hR hK hi hu hb ρ p hp hs hD hl hk hf h0
  simp only [hx, diagonalRay_neg] at h
  exact tempered_diagonal_inv_rate R hU hd hR hK μ π hi hu ht (T.mem x).2 (T.mem (p v)).2 h

end Quotient

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
