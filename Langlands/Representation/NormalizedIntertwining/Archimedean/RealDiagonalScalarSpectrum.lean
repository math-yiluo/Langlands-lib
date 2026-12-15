import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalPairedSpectrum
import Langlands.Representation.RealReductive.Vogan.FiniteLieSupportQuotient

/-! # A padded string for a finite scalar block -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
open private covector_diagonal_basis from Langlands.Representation.Archimedean.MatrixLeviLowestWeight
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.Algebra.HarishChandra Langlands.Classification.SegmentProductCuspidalEmbedding
open private spectralString negativeWeightSum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights
open scoped TensorProduct

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (C : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (m : ℕ) (c : ℕ × ℕ)
  (X : Block ℝ n) (a : ℂ)
local notation "N" => (fun _ : Unit => n)
local notation "E" => glRealPairedLieProduct σ hσ
local notation "D" => realBlockPairModule X
local notation "d" => translationDiagonalLie σ hσ

private theorem scalarBlock_diagonal (i : Fin n) :
    (E).symm (glBasis ℂ N ⟨(),i,i⟩) = d (Pi.single i 1) := by
  change (glRealPairedLieMatrix σ hσ).symm ((glBasis ℂ N ⟨(),i,i⟩) ()) =
    (glRealPairedLieMatrix σ hσ).symm (Matrix.diagonal (Pi.single i 1))
  rw [glBasis_apply,Matrix.diagonal_single]
  change (glRealPairedLieMatrix σ hσ).symm
    (Pi.single (M := fun _ : Unit => Matrix (Fin n) (Fin n) ℂ) () (Matrix.single i i 1) ()) = _
  rw [Pi.single_eq_same]

private theorem scalarBlock_weight [FiniteDimensional ℂ (D).Space]
    (ha : ∀ i x, (D).lieAction (d (Pi.single i 1)) x = a • x)
    (hb : RealDiagonalWeightBasis σ hσ C m c)
    (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : ∀ z : (glReal n).envelopingCenter,
      (∀ y, lift ℂ (lieTensorRepresentation (D).lieAction C.lieAction) z.val y = 0) → χ z = 0) :
    ∃ w : Fin n → ℝ, RealDiagonalWeightBounds m c w ∧ Monotone w ∧
      χ = realPairedNormalizedCharacter σ hσ (fun i => a + w i - rho n i) := by
  classical
  obtain ⟨I,hI,b,w,hw⟩ := hb
  let _ := Fintype.ofFinite I
  have : FiniteDimensional ℂ C.Space :=
    FiniteDimensional.of_injective b.equivFun.toLinearMap b.equivFun.injective
  let R := lieTensorRepresentation (D).lieAction C.lieAction
  obtain ⟨W,_,_,_,_,τ,f,hs,hf,hτ⟩ := finiteLieSupportQuotient (glReal n) R χ hχ
  let H := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)
  let π := τ.comp (E).symm.toLieHom
  have hact : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ N)),
       lift ℂ π z.val = (χ.comp H.symm.toAlgHom) z • 1 := by
    intro z
    obtain ⟨u,rfl⟩ := H.surjective z
    change lift ℂ π (LieEnvelopingEquiv.enveloping E u.val) = χ (H.symm (H u)) • 1
    rw [H.symm_apply_apply]
    have he : π.comp (E).toLieHom = τ := by
      apply LieHom.ext
      intro Y
      exact congrArg τ ((E).symm_apply_apply Y)
    rw [lift_enveloping_apply, he]
    exact (hτ u).trans (Algebra.algebraMap_eq_smul_one _)
  obtain ⟨μ, l, hl, hMono, hDiag, hchar⟩ := matrixLeviLowestWeight N π (χ.comp H.symm.toAlgHom) hact
  have hex : ∃ (x : (D).Space) (j : I), l (f (x ⊗ₜ[ℂ] b j)) ≠ 0 := by
    by_contra! h
    apply hl
    ext y
    obtain ⟨u,rfl⟩ := hs y
    rw [LinearMap.zero_apply]
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | tmul x y =>
      rw [← b.sum_equivFun y, TensorProduct.tmul_sum, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [TensorProduct.tmul_smul,map_smul,map_smul,h,smul_zero]
  obtain ⟨x,j,hx⟩ := hex
  have hμ (i : Fin n) : μ () i = a + w j i := by
    apply mul_right_cancel₀ hx
    let u := x ⊗ₜ[ℂ] b j
    have hy : R (d (Pi.single i 1)) u = (a + w j i) • u := by
      unfold R u
      rw [lieTensorRepresentation_tmul,ha,(hw j).2]
      simp [Pi.single_apply,add_smul,TensorProduct.smul_tmul']
    rw [← covector_diagonal_basis N π l μ hDiag ⟨(),i⟩]
    change l (τ ((E).symm (glBasis ℂ N ⟨(),i,i⟩)) (f u)) = _
    rw [scalarBlock_diagonal,← hf,hy,map_smul,map_smul,smul_eq_mul]
  refine ⟨w j,(hw j).1,?_,?_⟩
  · intro i k hik
    simpa only [hμ,Complex.add_re,Complex.ofReal_re,add_le_add_iff_left] using hMono () hik
  · have hparam : (fun _ : Unit => fun i => a + (w j i : ℂ) - rho n i + rho n i) = μ := by
      funext k i
      cases k
      rw [hμ,sub_add_cancel]
    unfold realPairedNormalizedCharacter
    rw [hparam,← hchar]
    ext z
    exact (congrArg χ (H.symm_apply_apply z)).symm

/-- The one-string estimate for a finite-dimensional block whose diagonal
units act by a common scalar, padded by an unchanged second string. -/
def RealDiagonalScalarSpectrumStatement (s : ℂ) (b : ℝ) : Prop :=
  ∀ [FiniteDimensional ℂ (D).Space],
  a.re = b - ((n : ℝ)-1)/2 →
  (∀ i x, (D).lieAction (d (Pi.single i 1)) x = a • x) →
  RealDiagonalWeightBasis σ hσ C m c →
  RealDiagonalTensorSpectrum X s C n m (b+s.re) 0 c (spectralString n (b+s.re) 0)

theorem realDiagonalScalarSpectrum (s : ℂ) (b : ℝ) :
    RealDiagonalScalarSpectrumStatement σ hσ C m c X a s b := by
  intro _ ha hD hb y hy
  obtain ⟨w,hw,hm,hχ⟩ := scalarBlock_weight σ hσ C m c X a hD hb
    (realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) y) hy
  rw [realDiagonalShiftedSupport_eq σ hσ s hχ]
  let v (i : Fin n) := w i.rev
  refine ⟨v,0,fun i j h => hm (Fin.rev_le_iff.mpr (by simpa using h)),
    fun _ _ _ => le_rfl, fun i => ⟨(hw.2.1 i.rev).1,Nat.cast_nonneg _⟩,?_,?_,?_⟩
  · have hv : negativeWeightSum v = negativeWeightSum w :=
      Equiv.sum_comp Fin.revPerm (fun i => max 0 (-w i))
    rw [hv,show negativeWeightSum (0 : Fin n → ℝ) = 0 by simp [negativeWeightSum],add_zero]
    exact hw.2.2.1
  · simp only [Pi.zero_apply, Finset.sum_const_zero,add_zero]
    exact (Equiv.sum_comp Fin.revPerm w).trans hw.2.2.2
  · rw [add_zero,sub_zero]
    apply congrArg (· + spectralString n (b+s.re) 0)
    rw [realDiagonalShiftedSupport, Multiset.map_map, Multiset.map_coe, List.map_ofFn,
      ofFn_multiset_eq_sum,spectralString,ofFn_multiset_eq_sum,← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro i _
    change {((a + (w i.rev : ℂ) - rho n i.rev) + s).re} = ({b+s.re+v i-i.val} : Multiset ℝ)
    simp [rho,v,ha]
    ring

#check RealDiagonalScalarSpectrumStatement
end Langlands.NormalizedIntertwining.Archimedean
