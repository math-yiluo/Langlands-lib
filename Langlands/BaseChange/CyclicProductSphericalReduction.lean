import Langlands.BaseChange.CyclicProductConcordance
import Langlands.BaseChange.FundamentalLemmaStatement
import Langlands.LocalField.PadicTowerModuleTopology

/-! # Spherical concordance in cyclic product coordinates -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.Correspondence Langlands.Unramified

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

local instance productGeneralLinearMeasurable {E : Type v} [CommRing E] [TopologicalSpace E]
    (n : ℕ) : MeasurableSpace (GeneralLinear n E) := borel _

local instance productGeneralLinearBorel {E : Type v} [CommRing E] [TopologicalSpace E]
    (n : ℕ) : BorelSpace (GeneralLinear n E) := ⟨rfl⟩

/-- The ordered fibre convolution of spherical functions is their product in
the spherical Hecke algebra with the normalized Haar measure. -/
theorem splitFiberConvolution_spherical {p : ℕ} [Fact p.Prime] (L : PadicField.{w} p)
    (r : ℕ) {m : ℕ} (ψ : Fin (m + 1) → SphericalHeckeAlgebra L r) :
    splitFiberConvolution (sphericalHaar L r) (fun i => ⇑(ψ i)) =
      ⇑((List.ofFn ψ).prod) := by
  have := LocalFieldTopology.generalLinear_secondCountableTopology L.Carrier (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace L.Carrier (r + 1)
  induction m with
  | zero =>
    funext x
    simp [List.ofFn_succ]
  | succ m ih =>
    funext x
    let Φ : Fin (m + 2) → GeneralLinear (r + 1) L.Carrier → ℂ := fun i => ⇑(ψ i)
    have htail : splitFiberConvolution (sphericalHaar L r) (Fin.tail Φ) =
        ⇑((List.ofFn (Fin.tail ψ)).prod) := ih (Fin.tail ψ)
    have hprod : (List.ofFn ψ).prod = ψ 0 * (List.ofFn (Fin.tail ψ)).prod := by
      simp only [Fin.tail_def, List.ofFn_succ, List.prod_cons]
    calc
      splitFiberConvolution (sphericalHaar L r) Φ x =
          Hecke.convolutionIntegral (sphericalHaar L r) (Φ 0)
            (splitFiberConvolution (sphericalHaar L r) (Fin.tail Φ)) x :=
        splitFiberConvolution_succ _ Φ
          (fun i => (ψ i).val.locallyConstant.continuous)
          (fun i => (ψ i).val.hasCompactSupport) x
      _ = ((List.ofFn ψ).prod) x := by
        rw [htail, hprod]
        rfl

/-- The field fundamental lemma gives concordance of a tensor of spherical
functions in unramified cyclic product coordinates. The lower test is the
field base change of the ordered product in the spherical Hecke algebra. -/
def CyclicProductSphericalReductionStatement : Prop :=
  FundamentalLemmaStatement.{u, w} →
    ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{w} p)
      [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
      (E : Type v) [CommRing E] [Algebra F.Carrier E]
      [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F.Carrier E]
      (σ : E ≃ₐ[F.Carrier] E) (τ : L.Carrier ≃ₐ[F.Carrier] L.Carrier)
      (m d r : ℕ), IsCyclicAlgebra σ ((m + 1) * d) → IsCyclicAlgebra τ d →
      L.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex →
      ∀ (c : E ≃ₐ[F.Carrier] (Fin (m + 1) → L.Carrier))
        (hc : Continuous c) (hc' : Continuous c.symm),
        (∀ (x : E) (i : Fin m), c (σ x) i.castSucc = c x i.succ) →
        (∀ x : E, c (σ x) (Fin.last m) = τ (c x 0)) →
        ∀ (b : SphericalHeckeAlgebra L r →ₐ[ℂ] SphericalHeckeAlgebra F r),
          IsUnramifiedBaseChangeHom F L d r b →
        ∀ ψ : Fin (m + 1) → SphericalHeckeAlgebra L r,
          let κ := cyclicProductGLCoordinates (n := r + 1) c hc hc'
          AreConcordant σ ((m + 1) * d) (sphericalHaar F r)
            (Measure.map κ.symm (Measure.pi fun _ : Fin (m + 1) => sphericalHaar L r))
            (fun x => ∏ i, ψ i (κ x i)) ⇑(b (List.ofFn ψ).prod)

/-- Apply the field concordance to the spherical product and transport it
along the given cyclic product coordinates. -/
theorem cyclicProductSphericalReduction : CyclicProductSphericalReductionStatement.{u, v, w} := by
  intro hFL p _ F L _ _ E _ _ _ _ _ σ τ m d r hσ hτ he c hc hc' hshift hwrap b hb ψ κ
  have := PadicField.padicTowerModuleTopology p F L
  have := LocalFieldTopology.generalLinear_secondCountableTopology L.Carrier (r + 1)
  let ν := Measure.pi fun _ : Fin (m + 1) => sphericalHaar L r
  have hκ : MeasurePreserving κ (Measure.map κ.symm ν) ν := by
    have hκm : Measurable (⇑κ) := κ.continuous.measurable
    have hκinv : Measurable (⇑κ.symm) := κ.symm.continuous.measurable
    refine ⟨hκm, ?_⟩
    rw [Measure.map_map hκm hκinv]
    simp [Function.comp_def]
  have hφ := hFL p F L τ d r hτ he b hb (List.ofFn ψ).prod
  apply areConcordant_cyclicProduct_of_splitFiberConvolution c hc hc' hshift hwrap
    hσ.pow_eq_one hτ (sphericalHaar F r) (sphericalHaar L r) _ hκ
    (fun i => ⇑(ψ i)) (fun i => (ψ i).val.locallyConstant.continuous)
    (fun i => (ψ i).val.hasCompactSupport)
  rw [splitFiberConvolution_spherical]
  exact hφ

end Langlands.BaseChange
