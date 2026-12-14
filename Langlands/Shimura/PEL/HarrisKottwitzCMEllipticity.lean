import Langlands.Shimura.PEL.HarrisKottwitzCMGlobalEmbedding
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealEllipticity
import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

/-! # Real ellipticity of a CM Frobenius generator -/

noncomputable section
open NumberField Polynomial Langlands.CentralSimple
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount.CMGlobalEmbedding

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {T : CMFrobeniusField K n} {D : CentralSimpleUnitaryData E K A n}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (i : CMGlobalEmbedding T D)
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

include C in
/-- The diagonal point belongs to an elliptic maximal torus over the reals. -/
theorem elliptic : IsElliptic D i.point := by
  apply (regularRealEllipticity D C i.point i.regular).mpr
  intro τ z hz
  let := D.finite
  let := D.central
  let := D.simple
  let a := (D.rationalInvolution.underlyingUnit i.point : A)
  change z ∈ (C.realMatrixEquiv D.totallyRealBasis ((1 : ℝ) ⊗ₜ[ℚ] a) τ).charpoly.roots at hz
  rw [C.realMatrixEquiv_one_tmul] at hz
  let : Algebra E ℝ := τ.toAlgebra
  let : Algebra K ℂ := (Φ τ).toAlgebra
  have hp := FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) a
  change (reducedCharpoly K A a).map (Φ τ) = (C.evaluation a τ).charpoly at hp
  rw [← hp, i.polynomial] at hz
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral _) T.generator.adjoin
  have h : aeval z (minpoly K b.gen) = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots ((minpoly.monic (Algebra.IsIntegral.isIntegral _)).map (Φ τ)).ne_zero).mp hz
  have hn := T.generator.normSq (b.lift z h).toRingHom
  change Complex.normSq (b.lift z h b.gen) = _ at hn
  rw [b.lift_gen] at hn
  exact hn

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem multiplier_pos : 0 < (D.rationalInvolution.multiplier i.point : ℚ) := by
  let φ : T.carrier →+* ℂ := Classical.choice inferInstance
  have h := Complex.normSq_pos.mpr ((_root_.map_ne_zero φ).mpr T.generator.gen_ne_zero)
  rw [T.generator.normSq] at h
  change 0 < (T.generator.multiplier : ℚ)
  exact_mod_cast h

end Langlands.Shimura.PEL.KottwitzPointCount.CMGlobalEmbedding

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- The locally liftable dual torus class in the regular invariant condition
is scalar for every field presentation appearing in that condition. -/
theorem trivialRegularInvariant (γ : D.rationalInvolution.similitudes) :
    TrivialRegularInvariant (D := D) γ := by
  intro F e S _ _ _ u hu ε ρ hε hρ hsc hperm t ht
  exact mem_range_dualTorusScalar_of_isLocallyLiftable F
    (IsAlgClosed.lift : S →ₐ[F] AlgebraicClosure E) ε hε ρ hρ hsc hperm ht

/-- The rational entry with the real and invariant conditions used in regular occurrence. -/
def CMGlobalEmbedding.regularEllipticPoint {T : CMFrobeniusField K n}
    (i : CMGlobalEmbedding T D) {Φ : (E →+* ℝ) → (K →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    {γ : D.rationalInvolution.similitudes // IsElliptic D γ ∧ IsRegularRational D γ ∧
      0 < (D.rationalInvolution.multiplier γ : ℚ) ∧ TrivialRegularInvariant (D := D) γ} :=
  ⟨i.point, i.elliptic C, i.regular, i.multiplier_pos, trivialRegularInvariant (D := D) i.point⟩

end Langlands.Shimura.PEL.KottwitzPointCount
