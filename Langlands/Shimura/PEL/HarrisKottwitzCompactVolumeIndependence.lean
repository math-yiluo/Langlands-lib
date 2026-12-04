import Langlands.Shimura.PEL.HarrisKottwitzCompactCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport
import Langlands.Shimura.Unitary.DefiniteUnitarySpectralConjugacy

/-! # Independence of the normalized volume of the definite centralizer -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Topology
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} [Field E] [NumberField E] [NumberField.IsTotallyReal E] {n : ℕ}

local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "s" => AlgebraInvolution.pi fun _ : I => signatureAdjoint n n

private theorem isConj_compactUnitaryPoints_of_charpoly_eq (p q : CompactUnitaryPoints E n)
    (h : ∀ i, (p i).val.val.charpoly = (q i).val.val.charpoly) : IsConj p q := by
  have he (i : I) := isConj_iff.mp (isConj_definiteUnitary_of_charpoly_eq (p i) (q i) (h i))
  choose k hk using he
  exact isConj_iff.mpr ⟨k, funext hk⟩

private theorem compactCentralizer_mem_conj {p q : CompactUnitaryPoints E n}
    (k : CompactUnitaryPoints E n) (hk : k * p * k⁻¹ = q) (x : compactCentralizer p) :
    k * x.val * k⁻¹ ∈ compactCentralizer q := by
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  rw [← hk]
  have hx := Subgroup.mem_centralizer_singleton_iff.mp x.property
  calc
    _ = k * (x.val * p) * k⁻¹ := by group
    _ = k * (p * x.val) * k⁻¹ := by rw [hx]
    _ = _ := by group

private theorem compactCentralizer_mem_conj_inv {p q : CompactUnitaryPoints E n}
    (k : CompactUnitaryPoints E n) (hk : k * p * k⁻¹ = q) (x : compactCentralizer q) :
    k⁻¹ * x.val * k ∈ compactCentralizer p := by
  have he : k⁻¹ * q * (k⁻¹)⁻¹ = p := by
    rw [← hk]
    group
  simpa only [inv_inv] using compactCentralizer_mem_conj k⁻¹ he x

private theorem conj_inv_conj (k x : CompactUnitaryPoints E n) : k⁻¹ * (k * x * k⁻¹) * k = x := by
  group

private theorem conj_conj_inv (k x : CompactUnitaryPoints E n) : k * (k⁻¹ * x * k) * k⁻¹ = x := by
  group

private theorem conj_mul_conj (k x y : CompactUnitaryPoints E n) :
    k * (x * y) * k⁻¹ = (k * x * k⁻¹) * (k * y * k⁻¹) := by
  group

private def compactCentralizerConj {p q : CompactUnitaryPoints E n} (k : CompactUnitaryPoints E n)
    (hk : k * p * k⁻¹ = q) : compactCentralizer p ≃ₜ* compactCentralizer q :=
  { toFun := fun x => ⟨k * x.val * k⁻¹, compactCentralizer_mem_conj k hk x⟩
    invFun := fun x => ⟨k⁻¹ * x.val * k, compactCentralizer_mem_conj_inv k hk x⟩
    left_inv := fun x => Subtype.ext (conj_inv_conj k x.val)
    right_inv := fun x => Subtype.ext (conj_conj_inv k x.val)
    map_mul' := fun x y => Subtype.ext (conj_mul_conj k x.val y.val)
    continuous_toFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    continuous_invFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }

private theorem compactCentralizer_volume_eq {p q : CompactUnitaryPoints E n} (h : IsConj p q)
    {c : ℝ} (hc : 0 < c)
    (η : Measure (compactCentralizer p)) [IsHaarMeasure η]
    (ν : Measure (compactCentralizer q)) [IsHaarMeasure ν]
    (hη : HasTraceDensity η (fun x => (definitePointUnit x.val : M))
      (skewCommutant s (definitePointUnit p : M)) c)
    (hν : HasTraceDensity ν (fun x => (definitePointUnit x.val : M))
      (skewCommutant s (definitePointUnit q : M)) c) :
    (η Set.univ).toReal = (ν Set.univ).toReal := by
  letI : BorelSpace (compactCentralizer p) := ⟨rfl⟩
  letI : BorelSpace (compactCentralizer q) := ⟨rfl⟩
  letI : CompactSpace (compactCentralizer q) := compactSpace_compactCentralizer q
  letI : SecondCountableTopology M₀ := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  letI : SecondCountableTopology M₀ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : M₀ ≃ₜ M₀ᵐᵒᵖ).symm.secondCountableTopology
  letI : SecondCountableTopology M₀ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology (signatureUnitary n n) :=
    TopologicalSpace.Subtype.secondCountableTopology (signatureUnitary n n : Set M₀ˣ)
  letI : SecondCountableTopology (compactCentralizer q) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (compactCentralizer q : Set (CompactUnitaryPoints E n))
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  let φ := compactCentralizerConj k hk
  let u := definitePointUnit k⁻¹
  let e := unitsConjAlgEquiv u
  have hu : u.val * s u.val = algebraMap ℝ M ((1 : ℝˣ) : ℝ) := by
    simp only [Units.val_one, map_one]
    exact funext fun i => ((signatureAdjoint n n).mem_unitary_iff ((k⁻¹ : CompactUnitaryPoints E n) i).val).mp
      ((k⁻¹ : CompactUnitaryPoints E n) i).property
  have he (x : CompactUnitaryPoints E n) :
      (definitePointUnit (k * x * k⁻¹) : M) = e (definitePointUnit x : M) := by
    simp only [e, unitsConjAlgEquiv_apply, u, map_mul, map_inv, inv_inv, Units.val_mul]
  have hlie : (skewCommutant s (definitePointUnit p : M)).map e.toLinearMap =
      skewCommutant s (definitePointUnit q : M) := by
    rw [← hk, he]
    exact map_skewCommutant_unitsConjAlgEquiv s u 1 hu _
  have hmat (x : compactCentralizer p) :
      (definitePointUnit (φ x).val : M) = e (definitePointUnit x.val : M) := he x.val
  have hpres (X Y : M) : productMatrixTraceForm (e X) (e Y) = productMatrixTraceForm X Y :=
    productMatrixTraceForm_units_conj u⁻¹ X Y
  letI : IsHaarMeasure (η.map φ) := φ.isHaarMeasure_map η
  have hd := HasTraceDensity.map_of_algEquiv
    (mat' := fun x : compactCentralizer q => (definitePointUnit x.val : M))
    φ.toHomeomorph e hlie hmat hpres hη
  have hmap : η.map φ = ν :=
    eq_of_hasTraceDensity (productMatrixTraceForm_nondegenerate_definite q) hc hd hν
  rw [← hmap, show η.map φ = η.map φ.toHomeomorph.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply, Set.preimage_univ]

variable {F : Type v} {A : Type w}
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The volume at any fixed positive trace-density scale is independent
of the choice of definite unitary point with the prescribed spectrum. -/
theorem CompactFormMeasure.volume_eq {γ : AlgebraInvolution.Points D.rationalInvolution ℝ}
    {c c' : ℝ} (hc : 0 < c) (hcc' : c = c')
    (P : CompactFormMeasure D C γ c) (Q : CompactFormMeasure D C γ c') :
    (P.measure Set.univ).toReal = (Q.measure Set.univ).toReal := by
  subst c'
  letI : IsHaarMeasure P.measure := P.haar
  letI : IsHaarMeasure Q.measure := Q.haar
  have h := isConj_compactUnitaryPoints_of_charpoly_eq P.point Q.point
    (fun τ => (P.spectrum τ).trans (Q.spectrum τ).symm)
  exact compactCentralizer_volume_eq h hc P.measure Q.measure P.normalizedDensity Q.normalizedDensity

end Langlands.Shimura.KottwitzReal
