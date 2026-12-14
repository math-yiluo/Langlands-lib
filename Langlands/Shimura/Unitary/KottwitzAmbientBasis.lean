import Langlands.Shimura.Unitary.KottwitzAmbientTangent

/-! # Determinant of the ambient tangent comparison -/
noncomputable section

open NumberField
open Langlands.BaseChange Langlands.Global
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_comp
  changeCoefficients_tmul changeCoefficients_injective changeCoefficients_involution
  changeCoefficients_scalar changeCoefficients_eq_rTensor pointsMap_apply_apply)
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzDual KottwitzUnramified Langlands.Global.AdelicFunctoriality
variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
set_option maxHeartbeats 1500000

set_option hygiene false in
local notation "Fp" => BaseField p
set_option hygiene false in
local notation "Ω" => PadicAlgCl p
set_option hygiene false in
local notation "P" R:max => (R ⊗[ℚ] A)
set_option hygiene false in
local notation "G" => LocalPoints σ (rationalPrimePlace p)
set_option hygiene false in
local notation "Geo" => GeometricPoints σ p
local notation "Ad" R:max => unitConjugationAlgEquiv (F := R)
variable {S : Type*} [Field S] [Algebra ℚ S] [Algebra Fp S] [IsScalarTower ℚ Fp S]
namespace AmbientConjugator
variable {γ : G} {τ : S →ₐ[ℚ] S} {x y : σ.rationalInvolution.Points S}
  (H : AmbientConjugator γ τ x y)
set_option hygiene false in
local notation "f" => IsScalarTower.toAlgHom ℚ Fp S
set_option hygiene false in
local notation "extA" => changeCoefficients (A := A) f

/-- The ambient tangent map is linear over the rational completion. -/
def linearTangent : (P Fp × Fp) →ₗ[Fp] (P S × S) where
  toFun := H.tangent
  map_add' a b := by simp only [tangent, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' a z := by
    simp only [tangent, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
    rw [Algebra.smul_def, map_mul, changeCoefficients_scalar, map_mul, AlgEquiv.commutes,
      smul_eq_mul, map_mul]
    refine Prod.ext ?_ ?_
    · exact (Algebra.smul_def (algebraMap Fp S a) _).symm.trans (algebraMap_smul S a _)
    · exact (Algebra.smul_def a (f z.2)).symm

variable [Module.Finite ℚ A]

/-- A target basis normalized by geometric determinant one is the image of a
basis change of determinant one over the base field. -/
theorem exists_basis_change (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hγ : ∀ w, (chartEquiv c.charts γ.val.1.val w).charpoly.Separable)
    (V : CentralizerTangentVolume γ) (e : S →ₐ[ℚ] Ω) (he : e.comp f = baseEmbedding p)
    (g : Geo) (hg : g⁻¹ * σ.rationalInvolution.pointsMap e y * g = baseGeometricPoints γ)
    {b : Fin V.dimension → P S × S} (hb : IsCentralizerTangentBasis (p := p) τ x b)
    {M : Matrix (Fin V.dimension) (Fin V.dimension) Ω} (hM : M.det = 1)
    (hrel : ∀ j, transportTangent e g (b j) = ∑ i, M i j •
      transportTangent (baseEmbedding p) (1 : Geo) (V.basis i)) :
    ∃ B : Matrix (Fin V.dimension) (Fin V.dimension) Fp, B.det = 1 ∧
      ∀ j, H.linearTangent (∑ i, B i j • V.basis i) = b j := by
  classical
  let T₀ := fun k => transportTangent (baseEmbedding p) (1 : Geo) (V.basis k)
  have hli := linearIndependent_transportTangent_one V
  have htan (j) := H.forward c hγ e he g hg (V.basis_spec.1 j)
  choose q hq using fun j => (hb.2 _ (htan j).1).exists
  let Q : Matrix (Fin V.dimension) (Fin V.dimension) Fp := fun i j => q j i
  have hQ (j) : H.linearTangent (V.basis j) = ∑ i, Q i j • b i := hq j
  have hsemi (a : Fp) (z : P S × S) :
      transportTangent e g (a • z) = baseEmbedding p a • transportTangent e g z := by
    rw [← algebraMap_smul S a z, ← transportTangentSemilinear_apply,
      map_smulₛₗ, transportTangentSemilinear_apply]
    congr 1
    exact AlgHom.congr_fun he a
  have hMQ : (1 : Matrix (Fin V.dimension) (Fin V.dimension) Ω) = M * Q.map (baseEmbedding p) := by
    ext k j
    have e1 : ∑ i, (1 : Matrix (Fin V.dimension) (Fin V.dimension) Ω) i j • T₀ i =
        ∑ i, (M * Q.map (baseEmbedding p)) i j • T₀ i := by
      have hh : T₀ j = transportTangent e g (H.linearTangent (V.basis j)) := (htan j).2.symm
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [hh, hQ, ← transportTangentSemilinear_apply, map_sum]
      simp only [transportTangentSemilinear_apply, hsemi, hrel, Finset.smul_sum, smul_smul,
        Matrix.mul_apply, Matrix.map_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
    have e2 : ∑ i, ((1 : Matrix (Fin V.dimension) (Fin V.dimension) Ω) i j -
        (M * Q.map (baseEmbedding p)) i j) • T₀ i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, e1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ e2 k)
  have hdetQ : Q.det = 1 := by
    have ed := congrArg Matrix.det hMQ
    rw [Matrix.det_mul, Matrix.det_one, hM, one_mul] at ed
    have e' : (baseEmbedding p) Q.det = (baseEmbedding p) 1 := by
      rw [map_one, AlgHom.map_det]
      exact ed.symm
    exact (baseEmbedding p).toRingHom.injective e'
  have hQu : IsUnit Q.det := by rw [hdetQ]; exact isUnit_one
  refine ⟨Q⁻¹, ?_, fun j => ?_⟩
  · rw [Matrix.det_nonsing_inv, hdetQ, Ring.inverse_one]
  · rw [map_sum]
    simp only [map_smul, hQ]
    rw [sum_smul_sum_smul]
    have hQP : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQu
    have : ∀ i, (Q.mulVec fun k => Q⁻¹ k j) i = if i = j then 1 else 0 := by
      intro i
      have := congrFun (congrFun hQP i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [Matrix.mulVec, dotProduct]
      exact this
    simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end AmbientConjugator
end Langlands.Shimura.KottwitzLocal
