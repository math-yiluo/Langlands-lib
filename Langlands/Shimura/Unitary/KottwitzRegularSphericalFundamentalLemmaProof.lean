import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.Shimura.Unitary.KottwitzIwasawaDescent
import Langlands.Shimura.Unitary.KottwitzRegularSphericalFundamentalLemma
import Langlands.Shimura.Unitary.KottwitzSatakeCartanFixedField
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # The regular spherical fundamental lemma and Kottwitz's test functions -/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual GeometricChart

section Chart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

/-- In every geometric chart a regular semisimple element admits a diagonalizing
conjugator in the geometric similitude group. -/
theorem IsRegularSemisimple.isSemisimple {C : GeometricChart c θ}
    {gamma : LocalPoints σ (rationalPrimePlace p)} (hgamma : IsRegularSemisimple C gamma) :
    IsSemisimple C gamma := by
  classical
  by_cases hn : 0 < n
  · let L := PadicAlgCl p
    let e := AlgHom.id ℚ L
    let M := pointMatrices C e (baseGeometricPoints gamma)
    have hM (i : K →+* ℂ) :
        ∃ (q : (Matrix (Fin n) (Fin n) L)ˣ) (d : Fin n → L),
          q.val * M i = Matrix.diagonal d * q.val := by
      obtain ⟨q, d, _, hq⟩ :=
        Langlands.BaseChange.WeylTorus.exists_mul_eq_diagonal_mul (M i) (hgamma i)
          (IsAlgClosed.splits _)
      exact ⟨q, d, hq⟩
    choose q d hq using hM
    let bar := ComplexEmbedding.conjugate (K := K)
    have hbar (i : K →+* ℂ) : bar (bar i) = i := ComplexEmbedding.involutive_conjugate K i
    have hbar_ne (i : K →+* ℂ) : bar i ≠ i := fun hi =>
      IsTotallyComplex.complexEmbedding_not_isReal i (ComplexEmbedding.isReal_iff.mpr hi)
    let rank := Finite.equivFin (K →+* ℂ)
    let chosen (i : K →+* ℂ) : Prop := rank i < rank (bar i)
    have chosen_bar (i : K →+* ℂ) : chosen (bar i) ↔ ¬ chosen i := by
      change rank (bar i) < rank (bar (bar i)) ↔ ¬ rank i < rank (bar i)
      rw [hbar]
      exact ⟨not_lt_of_gt, fun hi =>
        lt_of_le_of_ne (le_of_not_gt hi) (fun he => hbar_ne i (rank.injective he))⟩
    let U (i : K →+* ℂ) :=
      if chosen i then (q i)⁻¹ else antidiagonalInverseTranspose (q (bar i))⁻¹
    have hU (i : K →+* ℂ) : U (bar i) = antidiagonalInverseTranspose (U i) := by
      by_cases hi : chosen i
      · have hj : ¬ chosen (bar i) := fun hj => (chosen_bar i).mp hj hi
        simp only [U, ite_eq_left hi, ite_eq_right hj, hbar]
      · have hj := (chosen_bar i).mpr hi
        simp only [U, ite_eq_right hi, ite_eq_left hj, antidiagonalInverseTranspose_involutive]
    let eP := AlgHom.id ℚ_[p] L
    have hrestrict : eP.restrictScalars ℚ = e := AlgHom.ext fun _ => rfl
    have hEquiv : IsEquivariantTuple θ (eP.restrictScalars ℚ) (fun i => (U i).val) := by
      intro δ hδ i a b
      have hδid : δ = 1 := AlgEquiv.ext hδ
      rw [hδid, map_one]
      rfl
    have hSim (i : K →+* ℂ) :
        (U i).val * (Matrix.of fun a b => (U (bar i)).val b.rev a.rev) =
          Matrix.diagonal (fun _ => eP (↑(1 : Lˣ) : L)) := by
      have hrev : (Matrix.of fun a b => (U (bar i)).val b.rev a.rev) = (U i)⁻¹.val := by
        ext a b
        rw [Matrix.of_apply, hU, antidiagonalInverseTranspose_apply, Fin.rev_rev, Fin.rev_rev]
      rw [hrev, Units.val_one, map_one, Matrix.diagonal_one]
      exact (U i).val_inv
    obtain ⟨g, hg, _⟩ := C.exists_pointMatrices_of_equivariant eP hn hEquiv 1 hSim
    rw [hrestrict] at hg
    have hgU (i : K →+* ℂ) : pointMatrixUnit C e i g = U i := by
      apply Units.ext
      exact congrFun hg i
    let y := g⁻¹ * baseGeometricPoints gamma * g
    have hdiag (i : K →+* ℂ) (hi : chosen i) : (pointMatrices C e y i).IsDiag := by
      have hui : U i = (q i)⁻¹ := ite_eq_left hi
      have hginv : pointMatrices C e g⁻¹ i = (q i).val := by
        rw [← pointMatrixUnit_val, map_inv, hgU, hui, inv_inv]
      change (pointMatrices C e (g⁻¹ * baseGeometricPoints gamma * g) i).IsDiag
      rw [pointMatrices_mul, pointMatrices_mul, hginv, ← pointMatrixUnit_val C e i g, hgU, hui]
      change ((q i).val * M i * ((q i)⁻¹).val).IsDiag
      rw [hq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      exact Matrix.isDiag_diagonal _
    refine ⟨g, fun i a b hab => ?_⟩
    change pointMatrices C e y i a b = 0
    by_cases hi : chosen i
    · exact hdiag i hi hab
    · have hother := hdiag (bar i) ((chosen_bar i).mpr hi)
      have hInv : (pointMatrices C e y⁻¹ (bar i)).IsDiag := by
        rw [← Matrix.inv_eq_left_inv (pointMatrices_inv_mul C e y (bar i)),
          ← hother.diagonal_diag, Matrix.inv_diagonal]
        exact Matrix.isDiag_diagonal _
      rw [pointMatrices_eq_multiplier_mul C e hn, hInv (fun he => hab (Fin.rev_injective he).symm),
        mul_zero]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact ⟨1, fun _ a => Fin.elim0 a⟩

variable [Module.Finite ℚ A]

/-- Stable matching at the semisimple elements restricts to the regular semisimple elements. -/
theorem UnramifiedExtensionDatum.StableMatching.regular {l : ℕ}
    {X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l}
    {f : LevelHecke.LevelHeckeAlgebra ℚ c.level}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup}
    (h : X.StableMatching f φ) : X.RegularStableMatching f φ := by
  unfold UnramifiedExtensionDatum.StableMatching at h
  unfold UnramifiedExtensionDatum.RegularStableMatching
  dsimp only at h ⊢
  intro gamma hgamma
  exact h gamma hgamma.isSemisimple

omit [Module.Finite ℚ A]

variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

/-- The extension and hyperspecial levels underlying a Kottwitz test datum. -/
def TestDatum.toUnramifiedExtensionDatum (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    UnramifiedExtensionDatum.{u, v, w, uU} c θ (localDegree p θ nfun * j) where
  cmUnramified := D.cmUnramified
  geometric := D.geometric
  extension := D.extension
  baseOpen := D.baseOpen
  baseCompact := D.baseCompact
  extensionOpen := D.extensionOpen
  extensionCompact := D.extensionCompact

/-- The Satake base change of a test datum is spherical base change for its extension datum. -/
def SphericalBaseChange.toUnramifiedExtensionBaseChange
    {D : TestDatum.{u, v, w, uU} c θ nfun j} (B : SphericalBaseChange hΦ D) :
    D.toUnramifiedExtensionDatum.SphericalBaseChange hΦ where
  baseIwasawa := B.baseIwasawa
  extensionIwasawa := B.extensionIwasawa
  hom := B.hom
  satake_eq := B.satake_eq

end Chart

/-- The spherical fundamental lemma implies its regular semisimple version. -/
theorem SimilitudeSphericalFundamentalLemma.regular
    (h : SimilitudeSphericalFundamentalLemma.{u, v, w, uU}) :
    RegularSimilitudeSphericalFundamentalLemma.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ c θ Φ hΦ l X B φ
  exact (h E K A σ n p c θ Φ hΦ l X B φ).regular

/-- The fundamental lemma for the hyperspecial units implies its regular semisimple version. -/
theorem SimilitudeUnitFundamentalLemma.regular
    (h : SimilitudeUnitFundamentalLemma.{u, v, w, uU}) :
    RegularSimilitudeUnitFundamentalLemma.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ c θ l X
  exact (h E K A σ n p c θ l X).regular

/-- Regular spherical base change matching applies to Kottwitz's test functions on all charts. -/
theorem regularSimilitudeSphericalFundamentalLemmaImpliesKottwitz :
    RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz.{u, v, w, uU} := by
  intro h E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n Φ hΦ nfun p _ c _ θ j _ D B _ _ gamma hgamma
  unfold StableOrbitalMatchingAt
  dsimp only
  intro _
  exact h E K A σ n p c θ Φ hΦ (localDegree p θ nfun * j) D.toUnramifiedExtensionDatum
    B.toUnramifiedExtensionBaseChange D.phi gamma hgamma

end Langlands.Shimura.KottwitzLocal
