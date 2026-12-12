import Langlands.BaseChange.Unitary.SimilitudeCompactCharacterProjector
import Langlands.BaseChange.Unitary.SimilitudeCyclicCompactConvolution
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.Unitary.SimilitudeScalarTorusNorm
import Langlands.Group.StarPolarIwasawa
import Mathlib.MeasureTheory.Integral.Pi

/-! # Convolution and cyclic pushforward for real compact sectors -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

scoped instance unitaryFactorMeasurableSpace (n : ℕ) : MeasurableSpace (U n) := borel _
scoped instance unitaryFactorBorelSpace (n : ℕ) : BorelSpace (U n) := ⟨rfl⟩

scoped instance unitaryFactorSecondCountable (n : ℕ) : SecondCountableTopology (U n) :=
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

scoped instance unitaryFactorCompactSpace (n : ℕ) : CompactSpace (U n) :=
  isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup

variable {I : Type} [Fintype I] {n l : ℕ}

private theorem continuous_sectorAction (p : SimilitudeArchimedeanSector I n) (i : I) :
    Continuous (fun x : (U n) × (Fin (p.dimension i) → ℂ) => p.compactType i x.1 x.2) :=
  continuous_compactCharacterAction (p.compactType i) (p.continuousType i)

private theorem sector_isIrreducible (p : SimilitudeArchimedeanSector I n) (i : I) :
    (p.compactType i).IsIrreducible :=
  isIrreducible_of_invariantSubmodules (p.compactType i) (p.dimension_pos i) (p.irreducible i)

/-- The product of compact character kernels is continuous. -/
theorem SimilitudeArchimedeanSector.continuous_compactProjector (p : SimilitudeArchimedeanSector I n) :
    Continuous p.compactProjector :=
  continuous_finsetProd _ fun i _ =>
    (continuous_compactCharacterKernel (p.compactType i)
      (continuous_sectorAction p i)).comp (continuous_apply i)

variable (ν : Measure (SimilitudeArchCompact I n)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

private theorem convolution_compactProjector_eq_prod
    (p r : SimilitudeArchimedeanSector I n) (y : SimilitudeArchCompact I n) :
    Hecke.convolutionIntegral ν p.compactProjector r.compactProjector y =
      ∏ i, Hecke.convolutionIntegral (similitudeProbabilityHaar (U n))
        (compactCharacterKernel (p.compactType i)) (compactCharacterKernel (r.compactType i)) (y i) := by
  let μ := similitudeProbabilityHaar (U n)
  let μ₀ := Measure.pi fun _ : I => μ
  have hν : ν = μ₀ := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ₀
  rw [hν]
  change (∫ x, (∏ i, compactCharacterKernel (p.compactType i) (x i)) *
    (∏ i, compactCharacterKernel (r.compactType i) ((x i)⁻¹ * y i)) ∂μ₀) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod
    (fun i x => compactCharacterKernel (p.compactType i) x *
      compactCharacterKernel (r.compactType i) (x⁻¹ * y i))

/-- A compact sector projector is convolution idempotent on the product group. -/
theorem convolution_compactProjector_self (p : SimilitudeArchimedeanSector I n) :
    Hecke.convolutionIntegral ν p.compactProjector p.compactProjector = p.compactProjector := by
  funext y
  rw [convolution_compactProjector_eq_prod ν p p y]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := (compactCharacterProjectorConvolution (K := U n) (similitudeProbabilityHaar _)).1
    _ (p.compactType i) (continuous_sectorAction p i) (sector_isIrreducible p i)
  exact congrFun h (y i)

/-- Two different compact sector kernels are orthogonal under convolution. -/
theorem convolution_compactProjector_eq_zero_of_ne
    (p r : SimilitudeArchimedeanSector I n) (hne : p.compactProjector ≠ r.compactProjector) :
    Hecke.convolutionIntegral ν p.compactProjector r.compactProjector = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, compactCharacterKernel (p.compactType i) ≠
      compactCharacterKernel (r.compactType i) := by
    by_contra! h
    apply hne
    funext x
    exact Finset.prod_congr rfl fun j _ => congrFun (h j) (x j)
  have hempty : IsEmpty ((r.compactType i).Equiv (p.compactType i)) :=
    ⟨fun u => hi (compactCharacterKernel_eq_of_equiv (p.compactType i) (r.compactType i) u).symm⟩
  funext y
  rw [convolution_compactProjector_eq_prod ν p r y]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h := (compactCharacterProjectorConvolution (K := U n) (similitudeProbabilityHaar _)).2
    _ _ (p.compactType i) (r.compactType i) (continuous_sectorAction p i)
      (continuous_sectorAction r i) (sector_isIrreducible p i) (sector_isIrreducible r i) hempty
  exact congrFun h (y i)

/-- Ordered compact multiplication in each real cycle. -/
def similitudeArchCompactNorm (l : ℕ) (x : SimilitudeArchCompact (I × Fin l) n) :
    SimilitudeArchCompact I n :=
  fun i => (List.ofFn fun s : Fin l => x (i, s)).prod

/-- The compact part of the archimedean norm pushes a repeated projector
forward to the base projector for probability Haar. -/
theorem integral_repeatTypes_compactProjector (hl : 0 < l)
    (ν' : Measure (SimilitudeArchCompact (I × Fin l) n)) [ν'.IsHaarMeasure] [IsProbabilityMeasure ν']
    (p : SimilitudeArchimedeanSector I n) (χ : SimilitudeArchScalarTorus (I × Fin l) →ₜ* Circle)
    (q : SimilitudeArchCompact I n → ℂ) (hq : Continuous q) :
    (∫ x, (p.repeatTypes χ).compactProjector x * q (similitudeArchCompactNorm l x) ∂ν') =
      ∫ y, p.compactProjector y * q y ∂ν := by
  let K := SimilitudeArchCompact I n
  let r : SimilitudeArchCompact (I × Fin l) n →* (Fin l → K) :=
    { toFun := fun x s i => x (i, s)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hr : Continuous r := continuous_pi fun s => continuous_pi fun i => continuous_apply (i, s)
  let e : SimilitudeArchCompact (I × Fin l) n ≃ᵐ (Fin l → K) :=
    { toFun := r
      invFun := fun x ij => x ij.2 ij.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := hr.measurable
      measurable_invFun := (continuous_pi fun ij =>
        (continuous_apply ij.1).comp (continuous_apply ij.2)).measurable }
  have he : MeasurePreserving e ν' (Measure.pi fun _ : Fin l => ν) :=
    MonoidHom.measurePreserving (f := r) hr e.surjective (by simp)
  have hprod (x : SimilitudeArchCompact (I × Fin l) n) :
      (p.repeatTypes χ).compactProjector x = ∏ s : Fin l, p.compactProjector (e x s) := by
    simp only [SimilitudeArchimedeanSector.compactProjector, SimilitudeArchimedeanSector.repeatTypes]
    rw [← Finset.univ_product_univ, Finset.prod_product, Finset.prod_comm]
    rfl
  have hnorm (x : SimilitudeArchCompact (I × Fin l) n) :
      similitudeArchCompactNorm l x = (List.ofFn (e x)).prod := by
    funext i
    symm
    change (Pi.evalMonoidHom (fun _ : I => U n) i) (List.ofFn (e x)).prod = _
    rw [map_list_prod, List.map_ofFn]
    rfl
  simp_rw [hprod, hnorm]
  rw [he.integral_comp e.measurableEmbedding (fun x => (∏ s, p.compactProjector (x s)) *
    q (List.ofFn x).prod)]
  exact integral_cyclicProduct_idempotent (K := K) ν hl _ p.continuous_compactProjector
    (convolution_compactProjector_self ν p) q hq

end Langlands.BaseChange.Unitary
