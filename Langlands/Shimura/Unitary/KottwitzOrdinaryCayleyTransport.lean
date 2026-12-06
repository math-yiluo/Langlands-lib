import Langlands.Shimura.Unitary.KottwitzRegularCentralizerDescent

/-! # Conjugation of ordinary centralizer tangent bases and Cayley boxes -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.TraceFormula

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : ℕ} [Fact p.Prime]

set_option hygiene false in
local notation "F" => BaseField p
local notation "G" => LocalPoints σ (rationalPrimePlace p)
local notation "B" => (F ⊗[ℚ] A)
local notation "C" => (B × F)
local notation "conj" g:max => conjChangeCoefficients (AlgHom.id ℚ F) g

private theorem conj_inv_apply (g : G) (a : B) : (conj g⁻¹) ((conj g) a) = a := by
  simp only [conjChangeCoefficients_apply, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
  change (g.1.1⁻¹ : Bˣ).val * (g.1.1.val * a * (g.1.1⁻¹ : Bˣ).val) * g.1.1.val = a
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

/-- Conjugation on the infinitesimal unit, with the infinitesimal multiplier fixed. -/
def ordinaryTangentConj (g : G) : C ≃ₗ[F] C where
  toFun z := ((conj g) z.1, z.2)
  invFun z := ((conj g⁻¹) z.1, z.2)
  left_inv z := Prod.ext (conj_inv_apply g z.1) rfl
  right_inv z := Prod.ext (by simpa only [inv_inv] using conj_inv_apply g⁻¹ z.1) rfl
  map_add' z z' := Prod.ext (map_add (conj g) z.1 z'.1) rfl
  map_smul' a z := Prod.ext (conjChangeCoefficients_smul (AlgHom.id ℚ F) g a z.1) rfl

theorem ordinaryTangentConj_apply (g : G) (z : C) :
    ordinaryTangentConj g z = ((conj g) z.1, z.2) := rfl

private theorem conj_unitPart (g s : G) : (conj g) s.1.1.val = (g * s * g⁻¹).1.1.val := by
  rw [conjChangeCoefficients_apply, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
  rfl

private theorem isCentralizerTangent_ordinaryTangentConj {x y g : G} (hy : g * x * g⁻¹ = y)
    {z : C} (hz : IsCentralizerTangent (AlgHom.id ℚ F) x z) :
    IsCentralizerTangent (AlgHom.id ℚ F) y (ordinaryTangentConj g z) := by
  rw [isCentralizerTangent_id_iff] at hz ⊢
  refine ⟨?_, ?_⟩
  · change (conj g) z.1 + σ.rationalInvolution.baseChange _ ((conj g) z.1) = algebraMap _ _ z.2
    rw [conjChangeCoefficients_involution, ← map_add, hz.1, conjChangeCoefficients_algebraMap,
      AlgHom.id_apply]
  · change y.1.1.val * (conj g) z.1 = (conj g) z.1 * y.1.1.val
    rw [← hy, ← conj_unitPart, ← map_mul, ← map_mul, hz.2]

/-- An ordinary centralizer tangent basis is transported by rational conjugation. -/
theorem isCentralizerTangentBasis_ordinaryTangentConj {x y g : G} (hy : g * x * g⁻¹ = y)
    {d : ℕ} {b : Fin d → C} (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F) x b) :
    IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F) y (fun i => ordinaryTangentConj g (b i)) := by
  let e := ordinaryTangentConj g
  refine ⟨fun i => isCentralizerTangent_ordinaryTangentConj hy (hb.1 i), ?_⟩
  intro z hz
  have hx : g⁻¹ * y * (g⁻¹)⁻¹ = x := by rw [← hy]; group
  have hz' : IsCentralizerTangent (AlgHom.id ℚ F) x (e.symm z) :=
    isCentralizerTangent_ordinaryTangentConj hx hz
  obtain ⟨a, ha, huniq⟩ := hb.2 (e.symm z) hz'
  have hexp (t : Fin d → F) : e (∑ i, t i • b i) = ∑ i, t i • e (b i) := by simp
  refine ⟨a, ?_, ?_⟩
  · change z = ∑ i, a i • e (b i)
    rw [← hexp, ← ha, e.apply_symm_apply]
  · intro t ht
    apply huniq
    apply e.injective
    rw [e.apply_symm_apply, hexp]
    exact ht

private theorem isCayleyPoint_ordinaryTangentConj (g : G) {z : C} {s : G}
    (hs : IsCayleyPoint z s) :
    IsCayleyPoint (ordinaryTangentConj g z) (g * s * g⁻¹) := by
  have hT : cayleyT (ordinaryTangentConj g z) = (conj g) (cayleyT z) := by
    simp only [cayleyT, ordinaryTangentConj_apply, conjChangeCoefficients_smul, map_sub,
      conjChangeCoefficients_algebraMap, AlgHom.id_apply]
  have hS : cayleyS (ordinaryTangentConj g z) = cayleyS z := rfl
  rw [isCayleyPoint_iff] at hs ⊢
  rw [hT, hS, ← map_one (conj g), ← map_sub, ← map_add, ← conj_unitPart, ← map_mul]
  refine ⟨hs.1.map _, ?_, ?_⟩
  · rw [hs.2.1, conjChangeCoefficients_smul, AlgHom.id_apply, map_add, map_one]
  · change ((g.1.2 * s.1.2 * g.1.2⁻¹ : Fˣ) : F) = _
    rw [mul_comm g.1.2, mul_inv_cancel_right, hs.2.2]

/-- Ordinary conjugation carries each Cayley box to the box in the conjugated basis. -/
theorem preimage_cayleyBox_ordinaryCentralizerConj {x y g : G} (hy : g * x * g⁻¹ = y)
    {d : ℕ} (b : Fin d → C) (m : ℕ) :
    ordinaryCentralizerConj hy ⁻¹'
      cayleyBox (p := p) (MonoidHom.id _) y (fun i => ordinaryTangentConj g (b i)) m =
      cayleyBox (p := p) (MonoidHom.id _) x b m := by
  ext s
  simp only [Set.mem_preimage, cayleyBox, Set.mem_ofPred_eq, ordinaryCentralizerConj_val]
  have hsum (a : Fin d → (rationalPrimePlace p).adicCompletionIntegers ℚ) :
      (∑ i, ((p : F) ^ m * (a i : F)) • ordinaryTangentConj g (b i)) =
        ordinaryTangentConj g (∑ i, ((p : F) ^ m * (a i : F)) • b i) := by simp
  constructor
  · rintro ⟨a, ha⟩
    rw [hsum] at ha
    have h := isCayleyPoint_ordinaryTangentConj g⁻¹ ha
    change IsCayleyPoint ((ordinaryTangentConj g).symm
      (ordinaryTangentConj g (∑ i, ((p : F) ^ m * (a i : F)) • b i)))
      (g⁻¹ * (g * s.val * g⁻¹) * (g⁻¹)⁻¹) at h
    rw [LinearEquiv.symm_apply_apply, show g⁻¹ * (g * s.val * g⁻¹) * (g⁻¹)⁻¹ = s.val by group]
      at h
    exact ⟨a, h⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, hsum a ▸ isCayleyPoint_ordinaryTangentConj g ha⟩

/-- Geometric transport back by the image of the conjugator recovers the original tangent
vector after scalar extension. -/
theorem transportTangent_ordinaryTangentConj (g : G) (z : C) :
    transportTangent (baseEmbedding p) (baseGeometricPoints g) (ordinaryTangentConj g z) =
      transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) z := by
  let f := AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p)
  let U : B := g.1.1.val
  let Ui : B := (g.1.1⁻¹ : Bˣ).val
  have hUiU : f Ui * f U = 1 := by
    rw [← map_mul, show Ui * U = 1 from Units.inv_mul _, map_one]
  rw [transportTangent_one, transportTangent]
  refine Prod.ext ?_ rfl
  change f Ui * f ((conj g) z.1) * f U = f z.1
  rw [conjChangeCoefficients_apply, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply,
    map_mul, map_mul]
  calc
    _ = (f Ui * f U) * f z.1 * (f Ui * f U) := by simp only [U, Ui, mul_assoc]
    _ = _ := by rw [hUiU, one_mul, mul_one]

end Langlands.Shimura.KottwitzLocal
