import Langlands.Shimura.PEL.HarrisKottwitzVirtualQuadraticEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMComponent
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMRealParity

/-! # Parity of a CM evaluation determinant from Frobenius -/
noncomputable section
open NumberField IsLocalRing AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
open Langlands.AbelianScheme Langlands.Global
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace WittQuadratic
open KottwitzLocal KottwitzDual KottwitzUnramified CrystalPeriod VirtualForms
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra K M] [Module.Finite K M]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {θ : ℂ ≃+* PadicAlgCl p} {C : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic C θ.toRingHom τ₀) (T : VirtualCMModel θ r g)
    [Algebra (ResidueField T.trait.R) k] (Δ : VirtualDieudonne p k)
local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀
local notation "W" => WittVector p k
local notation "ι" => algebraMap W (FractionRing W)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "B" => T.geometric k
local notation "N" => Δ.realization.obj ((B).pDivisibleGroup p)
local notation "f" => Q.generatorAction (K := K) T Δ

local notation "F" => FractionRing (WittVector p k)
local notation "σ'" => WittVector.FractionRing.frobenius p k
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective
variable [Algebra L M] {J : Type} [Field J] [CharZero J] (alg : Algebra ℚ M)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I L M)
    (i : J →+* FractionRing (WittVector p k))
    (D : QuadraticEvaluation alg Q i (Q.generatorAction (K := K) T Δ))
    (h : algebraMap (ResidueField T.trait.R) k = C.traitResidue T.trait)
    (z : J ⊗[ℚ] M)
    (hf : ∀ m y, D.form (z * (1 ⊗ₜ[ℚ] m)) ((Δ.realization.obj
      ((T.geometric k).pDivisibleGroup p)).F y) = WittVector.FractionRing.frobenius p k
        (D.form (1 ⊗ₜ[ℚ] m) y))

local notation "ord" => wittOrder p k
local notation "mCM" => (∑ τ, cmMultiplicity T.Φ (Φ τ))
local notation "oz" => ord (componentNormOver alg i Q.embedding z)

include h hf in
private theorem evaluation_difference {c : W} (hs : (σ) c = Q.a)
    (α : L →+* F) (hc : α Q.x = ι c)
    (u : Basis I W ((f).eigenspace c)) (v : Basis I W ((f).eigenspace Q.a)) :
    ord (evalMatrix alg b (onBasis alg u (D.restrict c)) 1).det = oz +
      ord (evalMatrix alg b (onBasis alg v (D.restrict Q.a)) 1).det + ↑mCM := by
  let φ := componentF (f) (Q.generator_commutes (K := K) T Δ) hs
  have hφ := (Q.cmComponent_order E T Δ h hs u v).2
  exact (evalMatrix_frobenius alg b u v i Q.embedding φ (D.restrict c) (D.restrict Q.a)
    (D.scalar Q.embedding Q.embedding_x) z (fun m y => hf m y.val)
    (D.det_ne_zero b α hc u)).trans (congrArg (_ + ·) hφ)

variable [IsAlgClosed k]
omit [NumberField K] [IsTotallyComplex K] [IsCMField L] [Module.Finite K M]
    [DecidableEq I] [CharP k p] [PerfectRing k p] in
include b in
private theorem lattice_rank : finrank W (N).X = 2 * Fintype.card I := by
  let := Δ.charP
  let := Δ.perfect
  have h₁ := Δ.realization.finrank_eq_height _ _
    ((B).pDivisibleGroup_hasHeight p (T.geometric_dimension k))
  rw [h₁]
  have h₂ := finrank_mul_finrank ℚ L M
  rw [Algebra.IsQuadraticExtension.finrank_eq_two, finrank_eq_card_basis b] at h₂
  exact T.Φ.two_mul_card.trans h₂.symm

/-- Full evaluation determinant of the field family against an integral basis
of the Dieudonné module of the geometric CM fibre. -/
def cmEvaluationDet (d : Basis (I ⊕ I) W (N).X) : F := (D.matrix b d).det

variable (nfun : (K →+* ℂ) → ℕ)
local notation "H" => (∑ τ, (nfun (Φ τ) : ℤ))
local notation "splitHere" => frobeniusPerm L p θ.toRingHom τ₀ = τ₀

include h hf in
/-- Given the split and inert orders of the returned field factors, the real
parity test can be read from the determinant on the full integral lattice. -/
theorem evaluation_parity (pair : ℤ) (hr : (splitHere → oz = -H) ∧
    (¬splitHere → Even (oz + H + pair))) :
    ∃ d : Basis (I ⊕ I) W (N).X, Q.cmEvaluationDet T Δ alg b i D d ≠ 0 ∧
      (RealParity (Φ) nfun T.Φ ↔ splitHere ∨ Even (ord (Q.cmEvaluationDet T Δ alg b i D d) + pair)) := by
  let hq := Q.generator_quadratic (K := K) T Δ
  obtain ⟨ha, hb⟩ := D.ranks b hq (lattice_rank T Δ b)
  let u := (finBasisOfFinrankEq W _ ha).reindex (Fintype.equivFin I).symm
  let v := (finBasisOfFinrankEq W _ hb).reindex (Fintype.equivFin I).symm
  have hm := D.matrix_order b hq u v
  refine ⟨jointBasis hq u v, hm.1, ?_⟩
  unfold cmEvaluationDet
  rw [RealParity, Finset.sum_add_distrib, even_iff_two_dvd, hm.2]
  by_cases hs : splitHere
  · have hd := Q.evaluation_difference E T Δ alg b i D h z hf (Q.frobenius_fixed hs).1
      Q.embedding Q.embedding_x u u
    have he := hr.1 hs
    rw [← Nat.cast_sum] at he
    exact iff_of_true (by omega) (Or.inl hs)
  · have hd := Q.evaluation_difference E T Δ alg b i D h z hf (Q.frobenius_swaps hs).2
      Q.other Q.other_x v u
    have he := hr.2 hs
    rw [← Nat.cast_sum, even_iff_two_dvd] at he
    rw [or_iff_right hs, even_iff_two_dvd]
    omega

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
