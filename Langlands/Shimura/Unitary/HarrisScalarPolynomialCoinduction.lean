import Langlands.Algebra.ParabolicLieCoinduction
import Langlands.Representation.Archimedean.RankOneProjectiveAction
import Langlands.Shimura.Unitary.HarrisPositiveCompactBlock
import Langlands.Shimura.Unitary.HarrisWittCenterFiniteness

/-! # The scalar polynomial model in Harris algebraic coinduction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Algebra.RankOneMatrix Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean.RankOneQuadric
open UniversalEnvelopingAlgebra MvPolynomial
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)
local notation "J" => Fin (r + 1)
local notation "D" => Fin (r + 2)
local notation "Mat" => Matrix D D ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "a" => (0 : D)
local notation "b" => Fin.last (r + 1)
local notation "P" => MvPolynomial (J ⊕ J) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ

private abbrev projectiveReindex :=
  Matrix.reindexAlgEquiv ℂ ℂ (harrisProjectiveIndex r)

/-- Take the distinguished matrix with the negative coordinate indexed by `none`. -/
def harrisProjectiveMatrix : 𝔤 →ₗ⁅ℂ⁆ Matrix (Option J) (Option J) ℂ :=
  ((projectiveReindex r).toAlgHom.toLieHom).comp (harrisMatrixCoordinateLie r d)

theorem harrisProjectiveMatrix_surjective : Function.Surjective (harrisProjectiveMatrix d r) :=
  (projectiveReindex r).surjective.comp (harrisMatrixCoordinateLie_surjective r d)

/-- The scalar polynomial Lie action at the distinguished place. -/
def harrisScalarPolynomialLie (parameter : Bool → ℂ) : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ P :=
  (projectiveLie parameter).comp (harrisProjectiveMatrix d r)

/-- The vector and covector charts both have the first positive basis
vector as their affine basepoint. -/
def harrisProjectiveBasepoint : J ⊕ J → ℂ :=
  Sum.elim (Pi.single (0 : J) 1) (Pi.single (0 : J) 1)

private abbrev B := wittBasis (harrisWitt_indices_ne r)

private def covector (v : D → ℂ) : ℂ := v a - v b

private theorem witt_basis_left :
    normalizedPoint false (harrisProjectiveBasepoint r) ∘ harrisProjectiveIndex r =
      B r (Pi.single a (1 : ℂ)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [normalizedPoint, wittBasis]
  | cast i =>
    change normalizedPoint false (harrisProjectiveBasepoint r) (harrisProjectiveIndex r i.castSucc) = _
    rw [harrisProjectiveIndex_castSucc]
    change (Pi.single (0 : J) (1 : ℂ) : J → ℂ) i = _
    have hb : i.castSucc ≠ b := Fin.castSucc_ne_last i
    by_cases hi : i = 0
    · subst i
      simp [wittBasis]
    · have hia : i.castSucc ≠ a := by
        intro he
        apply hi
        exact Fin.ext (congrArg (fun x : D => x.val) he)
      simp [wittBasis, hb, hia, Pi.single_eq_of_ne hi]

private theorem witt_basis_covector (v : D → ℂ) : covector r (B r v) = 2 * v b := by
  simp [covector, wittBasis, (harrisWitt_indices_ne r).symm]
  ring

private theorem signedCovector_eq (v : D → ℂ) :
    ((signedCovectorPoint (harrisProjectiveBasepoint r) ∘ harrisProjectiveIndex r) ⬝ᵥ v) =
      covector r v := by
  have h :
      signedCovectorPoint (harrisProjectiveBasepoint r) ∘ harrisProjectiveIndex r =
        Pi.single a (1 : ℂ) + Pi.single b (-1 : ℂ) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [signedCovectorPoint, (harrisWitt_indices_ne r).symm]
    | cast i =>
      change signedCovectorPoint (harrisProjectiveBasepoint r) (harrisProjectiveIndex r i.castSucc) = _
      rw [harrisProjectiveIndex_castSucc]
      change (Pi.single (0 : J) (1 : ℂ) : J → ℂ) i = _
      have hb : i.castSucc ≠ b := Fin.castSucc_ne_last i
      by_cases hi : i = 0
      · subst i
        simp
      · have hia : i.castSucc ≠ a := by
          intro he
          exact hi (Fin.ext (congrArg (fun x : D => x.val) he))
        simp [Pi.single_eq_of_ne hi, hia, hb]
  rw [h, add_dotProduct, single_dotProduct, single_dotProduct]
  simp [covector, sub_eq_add_neg]

private theorem wittConjugation_mulVec (M : Mat) (v : D → ℂ) :
    wittConjugation (harrisWitt_indices_ne r) M *ᵥ B r v = B r (M *ᵥ v) := by
  change Matrix.toLinAlgEquiv' (wittConjugation (harrisWitt_indices_ne r) M) (B r v) = _
  simp only [wittConjugation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply]
  change B r (Matrix.toLinAlgEquiv' M ((B r).symm (B r v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem reindexed_left_line (M : Mat) (c : ℂ)
    (hc : ∀ i : D, M i a = if i = a then c else 0) :
    projectiveReindex r (wittConjugation (harrisWitt_indices_ne r) M) *ᵥ
      normalizedPoint false (harrisProjectiveBasepoint r) =
        c • normalizedPoint false (harrisProjectiveBasepoint r) := by
  change (wittConjugation (harrisWitt_indices_ne r) M).submatrix
    (harrisProjectiveIndex r).symm (harrisProjectiveIndex r).symm *ᵥ _ = _
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, witt_basis_left, wittConjugation_mulVec]
  have h : M *ᵥ Pi.single a (1 : ℂ) = c • Pi.single a (1 : ℂ) := by
    rw [Matrix.mulVec_single_one]
    funext i
    change M i a = (c • (Pi.single a (1 : ℂ) : D → ℂ)) i
    by_cases hi : i = a
    · rw [hc i, ite_eq_left hi]
      simp [hi]
    · rw [hc i, ite_eq_right hi]
      simp [Pi.single_eq_of_ne hi]
  rw [h, map_smul, ← witt_basis_left]
  funext i
  simp

private theorem reindexed_right_line (M : Mat) (e : ℂ)
    (he : ∀ j : D, M b j = if j = b then e else 0) :
    signedCovectorPoint (harrisProjectiveBasepoint r) ᵥ*
      projectiveReindex r (wittConjugation (harrisWitt_indices_ne r) M) =
        e • signedCovectorPoint (harrisProjectiveBasepoint r) := by
  let w := signedCovectorPoint (harrisProjectiveBasepoint r) ∘ harrisProjectiveIndex r
  have hw (v : D → ℂ) :
      w ⬝ᵥ (wittConjugation (harrisWitt_indices_ne r) M *ᵥ v) = e * (w ⬝ᵥ v) := by
    obtain ⟨v, rfl⟩ := (B r).surjective v
    change (signedCovectorPoint (harrisProjectiveBasepoint r) ∘ harrisProjectiveIndex r) ⬝ᵥ _ = _
    rw [wittConjugation_mulVec, signedCovector_eq]
    change covector r (B r (M *ᵥ v)) =
      e * ((signedCovectorPoint (harrisProjectiveBasepoint r) ∘ harrisProjectiveIndex r) ⬝ᵥ B r v)
    rw [signedCovector_eq, witt_basis_covector, witt_basis_covector, Matrix.mulVec, dotProduct]
    have hz : ∑ j : D, M b j * v j = e * v b := by
      simp [he, ite_mul]
    rw [hz]
    ring
  have hr : w ᵥ* wittConjugation (harrisWitt_indices_ne r) M = e • w := by
    funext i
    have hz := hw (Pi.single i (1 : ℂ))
    rw [Matrix.dotProduct_mulVec, dotProduct_single_one, dotProduct_single_one] at hz
    exact hz
  funext j
  change ∑ i : Option J, signedCovectorPoint (harrisProjectiveBasepoint r) i *
      wittConjugation (harrisWitt_indices_ne r) M ((harrisProjectiveIndex r).symm i)
        ((harrisProjectiveIndex r).symm j) = _
  rw [← (harrisProjectiveIndex r).bijective.sum_comp]
  simp only [Equiv.symm_apply_apply]
  simpa only [Matrix.vecMul, dotProduct, w, Function.comp_apply, Pi.smul_apply,
    Equiv.apply_symm_apply] using
    congrFun hr ((harrisProjectiveIndex r).symm j)

omit [DecidableEq I] in
private theorem harrisProjectiveMatrix_eq_witt (X : 𝔤) :
    harrisProjectiveMatrix d r X =
      projectiveReindex r (wittConjugation (harrisWitt_indices_ne r) (harrisWittProjection d r X)) := by
  change projectiveReindex r (X.matrices d) =
    projectiveReindex r (wittConjugation (harrisWitt_indices_ne r)
      ((wittConjugation (harrisWitt_indices_ne r)).symm (X.matrices d)))
  rw [AlgEquiv.apply_symm_apply]

/-- The value of the two normalization exponents on the split centralizer. -/
def harrisWittScalarParameter (parameter : Bool → ℂ) (X : 𝔩) : ℂ :=
  parameter true * harrisWittProjection d r X b b -
    parameter false * harrisWittProjection d r X a a

/-- Evaluation at the compact basepoint. -/
def harrisScalarPolynomialEval : P →ₗ[ℂ] ℂ :=
  (aeval (harrisProjectiveBasepoint r)).toLinearMap

theorem harrisScalarPolynomialEval_levi (parameter : Bool → ℂ) (X : 𝔩) (p : P) :
    harrisScalarPolynomialEval r (harrisScalarPolynomialLie d r parameter (X : 𝔤) p) =
      harrisWittScalarParameter d r parameter X * harrisScalarPolynomialEval r p := by
  let M := harrisWittProjection d r X
  have hc (i : D) : M i a = if i = a then M a a else 0 := by
    by_cases hi : i = a
    · simp [hi]
    · rw [ite_eq_right hi]
      exact (mem_harrisWittLevi d r X).mp X.2 _ _ (by
        rw [weight_left]; exact ne_of_lt ((weight_le_zero hi).trans_lt (by decide)))
  have he (j : D) : M b j = if j = b then M b b else 0 := by
    by_cases hj : j = b
    · simp [hj]
    · rw [ite_eq_right hj]
      exact (mem_harrisWittLevi d r X).mp X.2 _ _ (by
        rw [weight_right (harrisWitt_indices_ne r)]
        exact ne_of_lt ((by decide : (-1 : ℤ) < 0).trans_le (zero_le_weight hj)))
  change aeval (harrisProjectiveBasepoint r)
    (projectiveLie parameter (harrisProjectiveMatrix d r (X : 𝔤)) p) = _
  rw [harrisProjectiveMatrix_eq_witt]
  exact aeval_projectiveLie_of_preserves_lines parameter _ _ _ _
    (reindexed_left_line r M _ hc) (reindexed_right_line r M _ he) p

theorem harrisScalarPolynomialEval_positive (parameter : Bool → ℂ) (Y : N) (p : P) :
    harrisScalarPolynomialEval r (harrisScalarPolynomialLie d r parameter (Y : 𝔤) p) = 0 := by
  obtain ⟨M, hM, hY⟩ := Y.2
  have hc (i : D) : M i a = if i = a then 0 else 0 := by
    rw [ite_self]
    exact (mem_positive.mp hM) _ _ (by rw [weight_left]; exact weight_le_one _ _ _)
  have he (j : D) : M b j = if j = b then 0 else 0 := by
    rw [ite_self]
    exact (mem_positive.mp hM) _ _ (by
      rw [weight_right (harrisWitt_indices_ne r)]; exact neg_one_le_weight _ _ _)
  change aeval (harrisProjectiveBasepoint r)
    (projectiveLie parameter (harrisProjectiveMatrix d r (Y : 𝔤)) p) = 0
  have hY' : harrisWittLie d r M = (Y : 𝔤) := hY
  rw [harrisProjectiveMatrix_eq_witt, ← hY', harrisWittProjection_wittLie,
    aeval_projectiveLie_of_preserves_lines parameter _ _ 0 0
      (reindexed_left_line r M 0 hc) (reindexed_right_line r M 0 he)]
  simp

/-- The Levi character for the two scalar normalization parameters. -/
def harrisScalarLeviCharacter (parameter : Bool → ℂ) : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ ℂ where
  toFun X := LinearMap.mulLeft ℂ (harrisWittScalarParameter d r parameter X)
  map_add' X Y := by
    apply LinearMap.ext
    intro c
    change harrisWittScalarParameter d r parameter (X + Y) * c =
      harrisWittScalarParameter d r parameter X * c + harrisWittScalarParameter d r parameter Y * c
    have h : ((X + Y : 𝔩) : 𝔤) = (X : 𝔤) + (Y : 𝔤) := rfl
    simp only [harrisWittScalarParameter, h, map_add, Matrix.add_apply]
    ring
  map_smul' c X := by
    apply LinearMap.ext
    intro w
    change harrisWittScalarParameter d r parameter (c • X) * w =
      c * (harrisWittScalarParameter d r parameter X * w)
    have h : ((c • X : 𝔩) : 𝔤) = c • (X : 𝔤) := rfl
    simp only [harrisWittScalarParameter, h, map_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro c
    let π := harrisScalarPolynomialLie d r parameter
    let q := harrisScalarPolynomialEval r
    let χ := harrisWittScalarParameter d r parameter
    have hc : q (C c) = c := by simp [q, harrisScalarPolynomialEval]
    have he (T : 𝔩) (p : P) : q (π (T : 𝔤) p) = χ T * q p :=
      harrisScalarPolynomialEval_levi d r parameter T p
    have h := he ⁅X, Y⁆ (C c)
    change q (π ⁅(X : 𝔤), (Y : 𝔤)⁆ (C c)) = χ ⁅X, Y⁆ * q (C c) at h
    rw [π.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      map_sub, he X, he Y, he Y, he X, hc] at h
    exact h.symm

/-- The enveloping-algebra map defined by scalar polynomial evaluation. -/
def harrisScalarPolynomialCoinduction (parameter : Bool → ℂ) :
    P →ₗ[ℂ] parabolicCoinduction (𝔩).incl N (harrisScalarLeviCharacter d r parameter) :=
  toParabolicCoinduction (𝔩).incl N (harrisScalarLeviCharacter d r parameter)
    (harrisScalarPolynomialLie d r parameter) (harrisScalarPolynomialEval r)
    (harrisScalarPolynomialEval_levi d r parameter)
    (harrisScalarPolynomialEval_positive d r parameter)

theorem harrisScalarPolynomial_moduleFinite (parameter : Bool → ℂ) :
    letI := representationModule (harrisScalarPolynomialLie d r parameter)
    Module.Finite (U 𝔤) P := by
  let π := harrisScalarPolynomialLie d r parameter
  let := representationModule π
  let : IsScalarTower ℂ (U 𝔤) P := IsScalarTower.of_algebraMap_smul fun c p => by
    change lift ℂ π (algebraMap ℂ (U 𝔤) c) p = c • p
    rw [AlgHom.commutes]
    rfl
  obtain ⟨B, hB⟩ := @exists_projectiveLie_generators J _ _ parameter
  let T := Submodule.span (U 𝔤) (B : Set P)
  have htop : T.restrictScalars ℂ = ⊤ := hB _ (fun p hp => Submodule.subset_span hp)
    (fun X p hp => by
      obtain ⟨Y, hY⟩ := harrisProjectiveMatrix_surjective d r X
      have h := T.smul_mem (ι ℂ Y) hp
      change lift ℂ π (ι ℂ Y) p ∈ T at h
      rw [lift_ι_apply] at h
      change projectiveLie parameter (harrisProjectiveMatrix d r Y) p ∈ T at h
      rwa [hY] at h)
  have he : T = ⊤ := eq_top_iff.mpr fun p _ => (eq_top_iff.mp htop) Submodule.mem_top
  exact ⟨⟨B, he⟩⟩

end Langlands.Shimura
