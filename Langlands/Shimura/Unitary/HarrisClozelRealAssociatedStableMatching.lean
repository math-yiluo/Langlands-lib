import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedCentralizerMass
import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistenceProof
import Langlands.Representation.RealReductive.UnitaryRankOneCompactMass
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Shimura.Unitary.HarrisClozelRegularRealNorm

/-! # Stable fibre matching from association at a real place

For an involution `σ` of `M_n(ℂ)` of signature type, `X ↦ J_p X^* J_p`, the Library's
`ClozelRealPlace.IsAssociated σ μG μU φ f` compares stable orbital integrals for centralizer
measures normalized by the trace form with a common density. This module shows that every Haar
measure on the twisted centralizer of a point with regular norm has a trace density, and deduces
the stable fibre matching `IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`) of
`φ` and `f` at every regular `θ`-fixed point, for `θ(g) = σ(g)⁻¹`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Topology MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.Shimura.ClozelRealPlace Langlands.RealReductive
open Langlands.RealReductive.UnitaryEulerPoincare Langlands.LinearLieGroup
open Langlands.Shimura.KottwitzLocal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

variable {n : ℕ}

/-- `GL_n(ℂ)`, the units of `MatrixAlgebra n`, is locally compact. -/
theorem complexGroup_locallyCompactSpace : LocallyCompactSpace (ComplexGroup n) := by
  have : IsModuleTopology ℝ (MatrixAlgebra n) := isModuleTopologyOfFiniteDimensional
  have : LocallyCompactSpace (MatrixAlgebra n) :=
    inferInstanceAs (LocallyCompactSpace (Unit → Fin n → Fin n → ℂ))
  exact (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := ℝ)
    (A := MatrixAlgebra n)).locallyCompactSpace

/-- `GL_n(ℂ)`, the units of `MatrixAlgebra n`, is second countable. -/
theorem complexGroup_secondCountableTopology : SecondCountableTopology (ComplexGroup n) := by
  have : IsModuleTopology ℝ (MatrixAlgebra n) := isModuleTopologyOfFiniteDimensional
  have : SecondCountableTopology (MatrixAlgebra n) :=
    inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))
  exact (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := ℝ)
    (A := MatrixAlgebra n)).isEmbedding.secondCountableTopology

section Density

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

/-- **Trace density of a Haar measure.** Let `σ` be the signature involution
`X ↦ J_p X^* J_p` of `M_n(ℂ)` and `δ` a point whose norm `σ.twistedNorm δ` is a regular point `t`
of the unitary group. Every Haar measure on the twisted centralizer of `δ` has a trace density on
the Lie algebra `twistedCentralizerLie σ δ`. -/
theorem exists_hasTraceDensity_twistedCentralizer {p : ℕ}
    (σ : Langlands.Shimura.AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    {δ : ComplexGroup n} {t : σ.unitary} (ht : ClozelRealPlace.IsRegular (t : ComplexGroup n))
    (hN : σ.twistedNorm δ = t) (μ : Measure (twistedCentralizer σ.inverseUnits δ))
    [IsHaarMeasure μ] :
    ∃ c : ℝ, ClozelRealPlace.HasTraceDensity μ (fun h => ((h : ComplexGroup n) : MatrixAlgebra n))
      (twistedCentralizerLie σ δ) c := by
  obtain rfl := eq_productUnitaryInvolution σ hσ
  have hreg : IsRegularPoint Unit n (fun _ => p) t := isRegularPoint_of_isRegular t ht
  let ψ := twistedCentralizerEquiv ht hN
  let χ : pointCentralizer Unit n (fun _ => p) t ≃ₜ*
      (centralizerUnitHom Unit n (fun _ => p) t).range :=
    rangeHomeomorph (isClosedEmbedding_centralizerUnitHom Unit n (fun _ => p) t)
  have hB : ((productMatrixTraceForm (I := Unit) (n := n)).restrict
      (centralizerLie Unit n (fun _ => p) (unitaryMatrices Unit n (fun _ => p) t))).Nondegenerate := by
    change ((productMatrixTraceForm (I := Unit) (n := n)).restrict
      (ClozelRealPlace.unitaryCentralizerLie (productUnitaryInvolution Unit n (fun _ => p))
        (unitaryMatrices Unit n (fun _ => p) t))).Nondegenerate
    rw [unitaryCentralizerLie_eq_skewCommutant]
    refine productMatrixTraceForm_nondegenerate_skewCommutant (fun _ => p) (t : (ProductMatrices Unit n)ˣ) 1
      (fun i => isSemisimple_toLin'_of_nodup (hreg i)) ?_
    rw [Units.val_one, map_one]
    exact ((productUnitaryInvolution Unit n (fun _ => p)).mem_unitary_iff _).mp t.property
  obtain ⟨η, hη, -, hd⟩ := exists_hasTraceDensity_of_isExpLieAlgebra
    (isExpLieAlgebra_centralizerRange Unit n (fun _ => p) t) (ψ.trans χ) hB one_pos
  have : IsHaarMeasure η := hη
  have : LocallyCompactSpace (ComplexGroup n) := complexGroup_locallyCompactSpace
  have hemb : IsClosedEmbedding (fun x : twistedCentralizer
      (productUnitaryInvolution Unit n (fun _ => p)).inverseUnits δ =>
      (((ψ.trans χ) x : (centralizerUnitHom Unit n (fun _ => p) t).range) :
        (ProductMatrices Unit n)ˣ)) :=
    (isClosedEmbedding_centralizerUnitHom Unit n (fun _ => p) t).comp
      ψ.toHomeomorph.isClosedEmbedding
  have : LocallyCompactSpace (twistedCentralizer
      (productUnitaryInvolution Unit n (fun _ => p)).inverseUnits δ) :=
    hemb.locallyCompactSpace
  have : SecondCountableTopology (ComplexGroup n) := complexGroup_secondCountableTopology
  have : SecondCountableTopology (twistedCentralizer
      (productUnitaryInvolution Unit n (fun _ => p)).inverseUnits δ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hμ := isMulLeftInvariant_eq_smul μ η
  have h1 := hd.nnreal_smul (haarScalarFactor μ η)
  rw [← hμ] at h1
  refine ⟨(haarScalarFactor μ η : ℝ) * 1, ?_⟩
  rw [hasTraceDensity_iff, twistedCentralizerLie_eq ht hN]
  exact h1

end Density

/-- A trace density of a Haar measure `μ` on the twisted centralizer of `δ`, for the signature
involution `σ` and a point `δ` whose norm is a regular point `t` of the unitary group: a constant
`c` with `HasTraceDensity μ _ (twistedCentralizerLie σ δ) c`, chosen by
`exists_hasTraceDensity_twistedCentralizer`. -/
def twistedCentralizerTraceDensity {p : ℕ}
    (σ : Langlands.Shimura.AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    {δ : ComplexGroup n} {t : σ.unitary} (ht : ClozelRealPlace.IsRegular (t : ComplexGroup n))
    (hN : σ.twistedNorm δ = t) (μ : Measure (twistedCentralizer σ.inverseUnits δ))
    [IsHaarMeasure μ] : ℝ :=
  (exists_hasTraceDensity_twistedCentralizer σ hσ ht hN μ).choose

/-- `twistedCentralizerTraceDensity` is a trace density of `μ`. -/
theorem hasTraceDensity_twistedCentralizerTraceDensity {p : ℕ}
    (σ : Langlands.Shimura.AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    {δ : ComplexGroup n} {t : σ.unitary} (ht : ClozelRealPlace.IsRegular (t : ComplexGroup n))
    (hN : σ.twistedNorm δ = t) (μ : Measure (twistedCentralizer σ.inverseUnits δ))
    [IsHaarMeasure μ] :
    ClozelRealPlace.HasTraceDensity μ (fun h => ((h : ComplexGroup n) : MatrixAlgebra n))
      (twistedCentralizerLie σ δ) (twistedCentralizerTraceDensity σ hσ ht hN μ) :=
  (exists_hasTraceDensity_twistedCentralizer σ hσ ht hN μ).choose_spec

section Bridge

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

/-- Carrying a measure along an equality of subgroups does not change its trace density. -/
theorem hasTraceDensity_transportOrbitSubgroupMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m : Measure H)
    (mat : G → MatrixAlgebra n) (V : Submodule ℝ (MatrixAlgebra n)) (c : ℝ) :
    ClozelRealPlace.HasTraceDensity (transportOrbitSubgroupMeasure h m) (fun x : H' => mat x)
        V c ↔
      ClozelRealPlace.HasTraceDensity m (fun x : H => mat x) V c := by
  subst h
  rfl

/-- **Stable fibre matching from association at a real place.** Let `σ` be the signature
involution `X ↦ J_{p₀} X^* J_{p₀}` of `M_n(ℂ)`, `θ(g) = σ(g)⁻¹` on `GL_n(ℂ)` and `U` the unitary
group of `σ`. If `φ` and `f` are associated for `μG` and `μU` (`ClozelRealPlace.IsAssociated`),
then they match stably on the fibre `{y | y θ(y) = p}` at every regular `θ`-fixed point `p` whose
centralizer is commutative, for every point of the fibre, all representatives and all conjugating
elements. -/
theorem isStableFibreMatching_of_isAssociated_real {p₀ : ℕ}
    (σ : Langlands.Shimura.AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n,
      σ X () = signatureMatrix n p₀ * star (X ()) * signatureMatrix n p₀)
    {μG : Measure (ComplexGroup n)} {μU : Measure σ.unitary}
    {φ : ComplexGroup n → ℂ} {f : σ.unitary → ℂ}
    (hA : ClozelRealPlace.IsAssociated σ μG μU φ f) {p : ComplexGroup n}
    {hθ : ∀ c, σ.inverseUnits.toMonoidHom (σ.inverseUnits.toMonoidHom c) = c}
    {hp : σ.inverseUnits.toMonoidHom p = p}
    {hC : ∀ c d : ComplexGroup n, Commute c p → Commute d p → Commute c d}
    {hj : IsEmbedding σ.unitary.subtype}
    {hrange : ∀ c, σ.inverseUnits.toMonoidHom c = c → ∃ u, σ.unitary.subtype u = c}
    {hjθ : ∀ u, σ.inverseUnits.toMonoidHom (σ.unitary.subtype u) = σ.unitary.subtype u}
    (hreg : ClozelRealPlace.IsRegular p)
    {y₀ : ComplexGroup n} (hy₀ : y₀ ∈ twistedNormFibre σ.inverseUnits.toMonoidHom p)
    (rD : ConjugacyRepresentatives σ.inverseUnits.toMonoidHom
      (twistedNormFibre σ.inverseUnits.toMonoidHom p))
    (rU : ConjugacyRepresentatives (MonoidHom.id σ.unitary)
      (conjugateStableSet σ.unitary.subtype p))
    (gU : Fin rU.count → ComplexGroup n)
    (hgU : ∀ l, σ.unitary.subtype (rU.rep l : σ.unitary) = (gU l)⁻¹ * p * gU l) :
    IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU μG μU φ f := by
  classical
  intro mC _ _ ν ν' hν hν'
  obtain ⟨γ, hγ⟩ := hrange p hp
  have hγp : ((γ : σ.unitary) : ComplexGroup n) = p := hγ
  have hNy₀ : σ.twistedNorm y₀ = p := hy₀
  have hregγ : ClozelRealPlace.IsRegular ((γ : σ.unitary) : ComplexGroup n) := by
    rw [hγp]; exact hreg
  have hNγ : σ.twistedNorm y₀ = ((γ : σ.unitary) : ComplexGroup n) := by rw [hNy₀, hγp]
  set c := twistedCentralizerTraceDensity σ hσ hregγ hNγ mC
  have hc := hasTraceDensity_twistedCentralizerTraceDensity σ hσ hregγ hNγ mC
  have hregy₀ : ClozelRealPlace.IsRegular (σ.twistedNorm y₀) := by rw [hNy₀]; exact hreg
  -- the unitary stable class
  let Φ (l : Fin rU.count) := fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l)
  have hconj (l : Fin rU.count) : IsConj p ((rU.rep l : σ.unitary) : ComplexGroup n) :=
    isConj_iff.2 ⟨(gU l)⁻¹, by rw [inv_inv]; exact (hgU l).symm⟩
  have hdens (l : Fin rU.count) : ClozelRealPlace.HasTraceDensity (Measure.map (Φ l) mC)
      (fun u : twistedCentralizer (MonoidHom.id σ.unitary) (rU.rep l : σ.unitary) =>
        (((u : σ.unitary) : ComplexGroup n) : MatrixAlgebra n))
      (ClozelRealPlace.unitaryCentralizerLie σ
        (((rU.rep l : σ.unitary) : ComplexGroup n) : MatrixAlgebra n)) c := by
    have htl : ClozelRealPlace.IsRegular ((rU.rep l : σ.unitary) : ComplexGroup n) :=
      (isRegular_iff_and_isElliptic_iff_of_isConj (hconj l)).1.1 hreg
    have hNl : σ.twistedNorm (twistedConj σ.inverseUnits (gU l) y₀) =
        ((rU.rep l : σ.unitary) : ComplexGroup n) := by
      rw [AlgebraInvolution.twistedNorm_twistedConj, hNy₀]
      exact (hgU l).symm
    refine hasTraceDensity_map_unitsConj hc (Φ l).toHomeomorph (gU l) ?_ fun h => ?_
    · rw [map_twistedCentralizerLie σ y₀ (gU l)]
      exact twistedCentralizerLie_eq htl hNl
    · rw [Langlands.Shimura.KottwitzReal.unitsConjAlgEquiv_apply]
      have e := congrArg Units.val
        (fibreCentralizerConjEquiv_apply hθ hp hC hy₀ hj hrange hjθ (hgU l) h)
      rw [Units.val_mul, Units.val_mul] at e
      exact e
  let M : ClozelRealPlace.UnitaryStableClass σ μU γ c :=
    { size := rU.count
      representatives := fun l => (rU.rep l : σ.unitary)
      stablyConjugate := fun l => by rw [hγp]; exact hconj l
      distinct := fun i i' hii' hcj => by
        apply hii'
        apply rU.distinct
        obtain ⟨x, hx⟩ := isConj_iff.1 hcj
        exact ⟨x⁻¹, Subgroup.mem_top _, by rw [inv_inv, MonoidHom.id_apply]; exact hx⟩
      exhaustive := fun γ' hγ' => by
        obtain ⟨x, hx⟩ := isConj_iff.1 hγ'
        have hmem : γ' ∈ conjugateStableSet σ.unitary.subtype p :=
          ⟨x⁻¹, by rw [inv_inv, ← hγp]; exact hx.symm⟩
        obtain ⟨i, z, -, hz⟩ := rU.covers ⟨γ', hmem⟩
        refine ⟨i, isConj_iff.2 ⟨z⁻¹, ?_⟩⟩
        rw [inv_inv]
        exact hz
      orbit := fun l =>
        { centralizer := Measure.map (Φ l) mC
          haar := (Φ l).isHaarMeasure_map mC
          rightInvariant := isMulRightInvariant_map (Φ l) mC
          density := hdens l
          quotient := ν' l
          compatible := hν' l } }
  -- the twisted stable class
  have hlie (i : Fin rD.count) :
      twistedCentralizerLie σ (rD.rep i : ComplexGroup n) = twistedCentralizerLie σ y₀ := by
    have h : σ.twistedNorm (rD.rep i : ComplexGroup n) = p := (rD.rep i).2
    exact twistedCentralizerLie_eq_of_sameRegularNorm σ hregy₀ (h.trans hNy₀.symm)
  let M' : ClozelRealPlace.TwistedStableClass σ μG y₀ c :=
    { size := rD.count
      representatives := fun i => (rD.rep i : ComplexGroup n)
      stablyConjugate := fun i => by
        have h : σ.twistedNorm (rD.rep i : ComplexGroup n) = p := (rD.rep i).2
        rw [h, hNy₀]
      distinct := fun i i' hii' h => hii' (rD.distinct i i' h)
      exhaustive := fun δ hδ => by
        obtain ⟨x, hx⟩ := isConj_iff.1 hδ
        have hmem : twistedConj σ.inverseUnits x δ ∈
            twistedNormFibre σ.inverseUnits.toMonoidHom p := by
          change σ.twistedNorm (twistedConj σ.inverseUnits x δ) = p
          rw [AlgebraInvolution.twistedNorm_twistedConj, ← hx, hNy₀]
          group
        obtain ⟨i, z, -, hz⟩ := rD.covers ⟨_, hmem⟩
        refine ⟨i, z * x⁻¹, Subgroup.mem_top _, ?_⟩
        change twistedConj σ.inverseUnits.toMonoidHom z _ = twistedConj σ.inverseUnits x δ at hz
        change twistedConj σ.inverseUnits.toMonoidHom (z * x⁻¹) _ = δ
        rw [← twistedConj_mul, hz]
        change twistedConj σ.inverseUnits.toMonoidHom x⁻¹
          (twistedConj σ.inverseUnits.toMonoidHom x δ) = δ
        rw [twistedConj_mul, mul_inv_cancel, twistedConj_one]
      orbit := fun i =>
        { centralizer := transportOrbitSubgroupMeasure
            (twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD.rep i).2 hy₀) mC
          haar := transportOrbitSubgroupMeasure_isHaarMeasure _ _
          rightInvariant := transportOrbitSubgroupMeasure_isMulRightInvariant _ _
          density := by
            rw [hlie i]
            exact (hasTraceDensity_transportOrbitSubgroupMeasure _ mC
              (fun g : ComplexGroup n => (g : MatrixAlgebra n)) _ c).2 hc
          quotient := ν i
          compatible := hν i } }
  have hNy : IsConj (σ.twistedNorm y₀) ((γ : σ.unitary) : ComplexGroup n) := by
    rw [hNy₀, hγp]
  exact ((hA.2.2.1 γ hregγ c M).2 y₀ hNy M').symm

end Bridge

end Langlands.Shimura.HarrisClozel
