import Langlands.Shimura.PEL.HarrisKottwitzOrderReduction
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPencil
import Langlands.Shimura.PEL.HarrisKottwitzHodgeColumns

/-! # Integral determinants of the matrix factors of the order -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] {j : L →+* K} {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  {k : Type} [Field k] (r : ResidueField (geometricIntegers p) →+* k)
  (H : Dat.CompletedOrderChart) {I : Type} [Fintype I]

local notation "hΦ" => isCMSection_harrisCMSection E j τ₀
set_option quotPrecheck false
local notation "Ow" i:max => (harrisPlace p θ i).1.adicCompletion K
local notation "φ" i:max => C.embeddingEvaluation hΦ D.totallyRealBasis i

/-- The factor of the completed order in the geometric integers. -/
def orderFactor (i : K →+* ℂ) : Dat.order →+* Matrix (Fin n) (Fin n) (geometricIntegers p) :=
  (placeInteger B i).mapMatrix.comp
    ((Pi.evalRingHom _ (harrisPlace p θ i)).comp (orderCoordinates H))

private def rationalFactor (i : K →+* ℂ) : A →+* Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
  (B.placeEmbedding i).mapMatrix.comp ((H.charts (harrisPlace p θ i)).toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[K] Ow i ⊗[K] A).toRingHom)

private theorem orderFactor_apply (i : K →+* ℂ) (a : Dat.order) :
    (orderFactor B H i a).map (geometricIntegers p).subtype = rationalFactor B H i a := by
  have h := congrArg (fun x => x (harrisPlace p θ i)) (orderCoordinates_spec H a)
  rw [padicMatrixChart_tmul, map_one] at h
  exact congrArg (fun x => x.map (B.placeEmbedding i)) h

private theorem rationalFactor_center (i : K →+* ℂ) (x : K) :
    rationalFactor B H i (algebraMap K A x) = Matrix.scalar _ (θ (i x)) := by
  change (H.charts (harrisPlace p θ i) ((1 : Ow i) ⊗ₜ[K] algebraMap K A x)).map _ = _
  rw [show (1 : Ow i) ⊗ₜ[K] algebraMap K A x =
    algebraMap (Ow i) (Ow i ⊗[K] A) (algebraMap K (Ow i) x) by
      rw [Algebra.algebraMap_eq_smul_one x, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl, AlgEquiv.commutes]
  change (Matrix.scalar (Fin n) (algebraMap K (Ow i) x)).map (B.placeEmbedding i) = _
  ext a b
  by_cases h : a = b <;> simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, h,
    ite_true, ite_false, map_zero, B.restricts]

/-- Over the geometric field each integral determinant polynomial is the
transport of the complex determinant at the same embedding. -/
theorem orderFactor_pencil (i : K →+* ℂ) (a : I → Dat.order) :
    MvPolynomial.map (geometricIntegers p).subtype (pencil (orderFactor B H i ∘ a)) =
      MvPolynomial.map θ (pencil fun t => (φ i) (a t)) := by
  let : Algebra.IsCentral K A := D.central
  let : IsSimpleRing A := D.simple
  let : FiniteDimensional K A := D.finite
  let : NeZero n := ⟨(Nat.zero_lt_of_lt D.rank_gt_one).ne'⟩
  rw [pencil_map, pencil_map]
  simp only [Function.comp_apply, orderFactor_apply]
  refine pencil_eq (θ.comp i) D.dimension (rationalFactor B H i)
    (θ.mapMatrix.comp (φ i)) (rationalFactor_center B H i) ?_ (fun t => (a t : A))
  intro x
  rw [RingHom.comp_apply, C.embeddingEvaluation_center]
  ext a b
  by_cases h : a = b <;> simp [RingHom.mapMatrix_apply, Matrix.scalar_apply, h]

/-- The order involution exchanges the determinant polynomials of conjugate factors. -/
theorem orderFactor_involution (i : K →+* ℂ) (a : I → Dat.order) :
    pencil (orderFactor B H i ∘ (Dat.orderInvolution ∘ a)) =
      pencil (orderFactor B H (ComplexEmbedding.conjugate i) ∘ a) := by
  let : Algebra.IsCentral K A := D.central
  let : IsSimpleRing A := D.simple
  let : FiniteDimensional K A := D.finite
  let : NeZero n := ⟨(Nat.zero_lt_of_lt D.rank_gt_one).ne'⟩
  apply MvPolynomial.map_injective (geometricIntegers p).subtype Subtype.val_injective
  rw [orderFactor_pencil, orderFactor_pencil]
  apply congrArg (MvPolynomial.map θ)
  let τ := (D.harrisHodgePELAlgebra C).involution
  let f : A →+* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => ((φ i) (τ x)).transpose
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intro x y; simp
      map_mul' := by intro x y; rw [τ.map_mul, map_mul, Matrix.transpose_mul] }
  have hf (x : K) : f (algebraMap K A x) = Matrix.scalar _ (ComplexEmbedding.conjugate i x) := by
    change ((φ i) ((D.harrisHodgePELAlgebra C).involution (algebraMap K A x))).transpose = _
    rw [(D.harrisHodgePELAlgebra C).onCenter, C.embeddingEvaluation_center,
      KottwitzDual.conjugate_apply (E := E)]
    simp [Matrix.scalar_apply]
  simp only [Function.comp_apply]
  rw [← pencil_transpose (fun t => (φ i) (Dat.orderInvolution (a t)))]
  exact pencil_eq (ComplexEmbedding.conjugate i) D.dimension f (φ (ComplexEmbedding.conjugate i))
    hf (C.embeddingEvaluation_center hΦ D.totallyRealBasis _) (fun t => (a t : A))

theorem orderReduction_involution_det (i : K →+* ℂ) (a : I → Dat.order) (z : I → k) :
    (∑ t, z t • orderReduction B r H (Dat.orderInvolution (a t)) i).det =
    (∑ t, z t • orderReduction B r H (a t) (ComplexEmbedding.conjugate i)).det := by
  have h := congrArg (MvPolynomial.map (r.comp (residue _))) (orderFactor_involution B H i a)
  rw [pencil_map, pencil_map] at h
  have he := congrArg (MvPolynomial.eval z) h
  rw [pencil_eval, pencil_eval] at he
  exact he

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
