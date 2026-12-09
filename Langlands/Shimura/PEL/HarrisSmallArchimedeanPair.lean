import Langlands.Shimura.PEL.HarrisSmallSimilitudes
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart

/-! # The real Harish-Chandra pair on a small Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k B B' : Type*} [CommRing k] [Ring B] [Ring B'] [Algebra k B] [Algebra k B']
  (s : AlgebraInvolution k B) (t : AlgebraInvolution k B') (e : B ≃ₐ[k] B')
  (he : ∀ x, e (s x) = t (e x))

include he in
private theorem equiv_mem_similitudeLieAlgebra_iff (x : B) :
    e x ∈ t.similitudeLieAlgebra ↔ x ∈ s.similitudeLieAlgebra := by
  change (∃ c : k, e x + t (e x) = algebraMap k B' c) ↔
    (∃ c : k, x + s x = algebraMap k B c)
  simp only [← he, ← map_add, ← e.commutes, e.injective.eq_iff]

/-- An intertwining algebra equivalence restricts to the Lie algebras of similitudes. -/
def similitudeLieEquivOfEquiv : s.similitudeLieAlgebra ≃ₗ⁅k⁆ t.similitudeLieAlgebra where
  toFun x := ⟨e x, (equiv_mem_similitudeLieAlgebra_iff s t e he x).mpr x.property⟩
  invFun y := ⟨e.symm y, (equiv_mem_similitudeLieAlgebra_iff s t e he _).mp
    (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e (x : B) y)
  map_smul' c x := Subtype.ext (_root_.map_smul e c (x : B))
  map_lie' {x y} := Subtype.ext (e.toLieEquiv.map_lie (x : B) y)

@[simp]
theorem similitudeLieEquivOfEquiv_val (x : s.similitudeLieAlgebra) :
    (similitudeLieEquivOfEquiv s t e he x).val = e x := rfl

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "G₀" => AlgebraInvolution.Points σ₀ ℝ

/-- The comparison of real tangent algebras is the restriction of the real algebra map. -/
def realLieEquiv : S.datum.realLieAlgebra ≃ₗ⁅ℝ⁆ D.realLieAlgebra :=
  AlgebraInvolution.similitudeLieEquivOfEquiv ((σ₀).baseChange ℝ) ((σ).baseChange ℝ)
    (S.rationalTensorEquiv ℝ) (S.rationalTensorEquiv_involution ℝ)

@[simp]
theorem realLieEquiv_val (X : S.datum.realLieAlgebra) :
    (S.realLieEquiv X).val = S.rationalTensorEquiv ℝ X := rfl

/-- Extension of the comparison of real tangent algebras to the complexified Lie algebras. -/
def complexLieEquiv : S.datum.complexLieAlgebra ≃ₗ⁅ℂ⁆ D.complexLieAlgebra where
  __ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) S.realLieEquiv.toLinearEquiv
  map_lie' {x y} := (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) S.realLieEquiv.toLieHom).map_lie x y

@[simp]
theorem complexLieEquiv_tmul (z : ℂ) (X : S.datum.realLieAlgebra) :
    S.complexLieEquiv (z ⊗ₜ X) = z ⊗ₜ S.realLieEquiv X := rfl

theorem realLieEquiv_realAdjoint (g : G₀) (X : S.datum.realLieAlgebra) :
    S.realLieEquiv (S.datum.realAdjoint g X) = D.realAdjoint (S.pointEquiv ℝ g) (S.realLieEquiv X) := by
  apply Subtype.ext
  change S.rationalTensorEquiv ℝ (g.realElement * X.val * (g⁻¹).realElement) =
    (S.pointEquiv ℝ g).realElement * (S.realLieEquiv X).val * ((S.pointEquiv ℝ g)⁻¹).realElement
  rw [map_mul, map_mul, ← map_inv, pointEquiv_realElement, pointEquiv_realElement, realLieEquiv_val]

theorem complexLieEquiv_complexAdjoint (g : G₀) (x : S.datum.complexLieAlgebra) :
    S.complexLieEquiv (S.datum.complexAdjoint g x) =
      D.complexAdjoint (S.pointEquiv ℝ g) (S.complexLieEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X => simp only [CentralSimpleUnitaryData.complexAdjoint_tmul, complexLieEquiv_tmul,
      realLieEquiv_realAdjoint]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [IsScalarTower E F A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "C₀" => S.charts C

/-- The Kottwitz homomorphisms have the same coordinates at corresponding real places. -/
theorem rationalTensorEquiv_kottwitzRealHom (z : ℂ) :
    S.rationalTensorEquiv ℝ (S.datum.kottwitzRealHom C₀ z) = D.kottwitzRealHom C z := by
  classical
  apply (D.realMatrixEquiv C).injective
  funext τ
  obtain ⟨τ₀, rfl⟩ := S.realEmbeddingEquiv.surjective τ
  rw [← S.realMatrixEquiv_apply, S.datum.realMatrixEquiv_kottwitzRealHom, D.realMatrixEquiv_kottwitzRealHom]
  have hd : τ₀ = (C₀).distinguished ↔ S.realEmbeddingEquiv τ₀ = C.distinguished := by
    rw [← S.realEmbeddingEquiv_charts_distinguished C, S.realEmbeddingEquiv.injective.eq_iff]
  change correctedComplexHom n (if τ₀ = (C₀).distinguished then n - 1 else n) (star z) =
    correctedComplexHom n (if S.realEmbeddingEquiv τ₀ = C.distinguished then n - 1 else n) (star z)
  simp only [hd]

theorem pointEquiv_mem_archimedeanCentralizer (g : G₀) :
    S.pointEquiv ℝ g ∈ D.archimedeanCentralizer C ↔ g ∈ S.datum.archimedeanCentralizer C₀ := by
  rw [D.mem_archimedeanCentralizer_iff, S.datum.mem_archimedeanCentralizer_iff]
  change (∀ z : ℂ, (S.pointEquiv ℝ g).realElement * D.kottwitzRealHom C z =
    D.kottwitzRealHom C z * (S.pointEquiv ℝ g).realElement) ↔
      (∀ z : ℂ, g.realElement * S.datum.kottwitzRealHom C₀ z =
        S.datum.kottwitzRealHom C₀ z * g.realElement)
  simp only [pointEquiv_realElement, ← S.rationalTensorEquiv_kottwitzRealHom C, ← map_mul,
    (S.rationalTensorEquiv ℝ).injective.eq_iff]

/-- The real point homeomorphism identifies the Harris archimedean centralizers. -/
def archimedeanCentralizerHomeomorph : S.datum.archimedeanCentralizer C₀ ≃ₜ* D.archimedeanCentralizer C :=
  ContinuousMulEquiv.mk' ((S.pointHomeomorph ℝ).toHomeomorph.subtype fun g =>
    (S.pointEquiv_mem_archimedeanCentralizer C g).symm) fun g h =>
      Subtype.ext (map_mul (S.pointHomeomorph ℝ) g.val h.val)

@[simp]
theorem archimedeanCentralizerHomeomorph_val (g : S.datum.archimedeanCentralizer C₀) :
    (S.archimedeanCentralizerHomeomorph C g).val = S.pointEquiv ℝ g.val := rfl

theorem rationalTensorEquiv_realExp (x : ℝ ⊗[ℚ] S.algebra) :
    S.rationalTensorEquiv ℝ (S.datum.realExp C₀ x) = D.realExp C (S.rationalTensorEquiv ℝ x) := by
  apply (D.realMatrixEquiv C).injective
  funext τ
  obtain ⟨τ₀, rfl⟩ := S.realEmbeddingEquiv.surjective τ
  rw [← S.realMatrixEquiv_apply, S.datum.realMatrixEquiv_realExp, D.realMatrixEquiv_realExp]
  calc
    _ = NormedSpace.exp (S.datum.realMatrixEquiv C₀ x τ₀) :=
      NormedSpace.map_exp
        (Pi.evalRingHom (fun _ : S.realField →+* ℝ => Matrix (Fin n) (Fin n) ℂ) τ₀)
        (continuous_apply τ₀) _
    _ = NormedSpace.exp (D.realMatrixEquiv C (S.rationalTensorEquiv ℝ x) (S.realEmbeddingEquiv τ₀)) :=
      congrArg NormedSpace.exp (S.realMatrixEquiv_apply C x τ₀)
    _ = _ := (NormedSpace.map_exp
      (Pi.evalRingHom (fun _ : E →+* ℝ => Matrix (Fin n) (Fin n) ℂ) (S.realEmbeddingEquiv τ₀))
      (continuous_apply _) _).symm

/-- The Lie equivalence takes the small exponential path to the original exponential path. -/
theorem pointEquiv_pointsExp (X : S.datum.realLieAlgebra) :
    S.pointEquiv ℝ (S.datum.pointsExp C₀ X) = D.pointsExp C (S.realLieEquiv X) := by
  have hscalar : AlgebraInvolution.lieScalar X.property =
      AlgebraInvolution.lieScalar (S.realLieEquiv X).property := by
    apply AlgebraInvolution.similitudeLieAlgebra_scalar_unique D.injective_algebraMap_real
      _ (AlgebraInvolution.add_apply_eq_lieScalar (S.realLieEquiv X).property)
    have hx := congrArg (S.rationalTensorEquiv ℝ) (AlgebraInvolution.add_apply_eq_lieScalar X.property)
    simpa only [map_add, rationalTensorEquiv_involution, AlgEquiv.commutes, realLieEquiv_val] using hx
  apply Subtype.ext
  refine Prod.ext (Units.ext (S.rationalTensorEquiv_realExp C X)) (Units.ext ?_)
  exact congrArg Real.exp hscalar

theorem archimedeanTangent_map (γ : ℝ → S.datum.archimedeanCentralizer C₀)
    (x : S.datum.complexLieAlgebra) (hγ : S.datum.archimedeanTangent C₀ γ x) :
    D.archimedeanTangent C (S.archimedeanCentralizerHomeomorph C ∘ γ) (S.complexLieEquiv x) := by
  obtain ⟨h0, X, rfl, hX⟩ := hγ
  refine ⟨?_, S.realLieEquiv X, S.complexLieEquiv_tmul _ _, fun ℓ => ?_⟩
  · simp [Function.comp_apply, h0]
  · exact hX (ℓ.comp (S.rationalTensorEquiv ℝ).toLinearMap)

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
