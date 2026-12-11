import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing

/-! # Stable fibre matching from association in a matrix model

For an involution `σ` of `M_n(E)` over `k`, the Library's `IsAssociated σ μG μU φ f`
(module `HarrisClozelPadicNonvanishing`) compares, at every regular semisimple `γ` of the unitary
group `U` of `σ`, the stable orbital integral of `f` with the stable twisted orbital integral of
`φ` over the `θ`-classes whose norm is conjugate to `γ`, for centralizer measures transported by
conjugation from one measure on `U_γ`. This module shows that it gives the stable fibre matching
`IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`) of `φ` and `f` at every
regular semisimple `θ`-fixed point `p` of `GL_n(E)` whose centralizer is commutative, for
`θ(g) = σ(g)⁻¹` and the inclusion of `U`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Topology MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula Langlands.CentralSimple
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.ClozelPadicPlace

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G}

/-- Carrying a measure along an equality of subgroups does not change its image under a function
of the underlying elements. -/
theorem map_transportOrbitSubgroupMeasure {X : Type*} [MeasurableSpace X] (h : H' = H)
    (m : Measure H) (F : G → X) :
    (transportOrbitSubgroupMeasure h m).map (fun x : H' => F x) =
      m.map (fun x : H => F x) := by
  subst h
  rfl

end Transport

section Model

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
  [TopologicalSpace E] [IsTopologicalRing E]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E))

/-- The measure on the centralizer `U_γ` of a point `γ` of the unitary group `U` of `σ` whose image
in `GL_n(E)` is a `θ`-fixed point `p`, for `θ(g) = σ(g)⁻¹`: the image of a measure `m` on the
`θ`-centralizer of a point `y` of the fibre `{y | y θ(y) = p}` under the isomorphism
`fibreCentralizerConjEquiv` (module `HarrisClozelPlaceFibreCentralizers`) with conjugating element
`1`. -/
def fibreUnitaryCentralizerMeasure {p y : GeneralLinear n E}
    (hθ : ∀ c, σ.inverseUnits.toMonoidHom (σ.inverseUnits.toMonoidHom c) = c)
    (hp : σ.inverseUnits.toMonoidHom p = p)
    (hC : ∀ c d : GeneralLinear n E, Commute c p → Commute d p → Commute c d)
    (hy : y ∈ twistedNormFibre σ.inverseUnits.toMonoidHom p)
    (hj : IsEmbedding σ.unitary.subtype)
    (hrange : ∀ c, σ.inverseUnits.toMonoidHom c = c → ∃ u, σ.unitary.subtype u = c)
    (hjθ : ∀ u, σ.inverseUnits.toMonoidHom (σ.unitary.subtype u) = σ.unitary.subtype u)
    {γ : σ.unitary} (hγ : σ.unitary.subtype γ = p)
    (m : Measure (twistedCentralizer σ.inverseUnits.toMonoidHom y)) :
    Measure (unitaryCentralizer σ γ) :=
  Measure.map (fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ
    (show σ.unitary.subtype γ = 1⁻¹ * p * 1 by rw [hγ]; group)) m

/-- The image of `fibreUnitaryCentralizerMeasure` in `GL_n(E)` is the image of the measure it was
carried from. -/
theorem map_fibreUnitaryCentralizerMeasure {p y : GeneralLinear n E}
    (hθ : ∀ c, σ.inverseUnits.toMonoidHom (σ.inverseUnits.toMonoidHom c) = c)
    (hp : σ.inverseUnits.toMonoidHom p = p)
    (hC : ∀ c d : GeneralLinear n E, Commute c p → Commute d p → Commute c d)
    (hy : y ∈ twistedNormFibre σ.inverseUnits.toMonoidHom p)
    (hj : IsEmbedding σ.unitary.subtype)
    (hrange : ∀ c, σ.inverseUnits.toMonoidHom c = c → ∃ u, σ.unitary.subtype u = c)
    (hjθ : ∀ u, σ.inverseUnits.toMonoidHom (σ.unitary.subtype u) = σ.unitary.subtype u)
    {γ : σ.unitary} (hγ : σ.unitary.subtype γ = p)
    (m : Measure (twistedCentralizer σ.inverseUnits.toMonoidHom y)) :
    (fibreUnitaryCentralizerMeasure σ hθ hp hC hy hj hrange hjθ hγ m).map
        (fun t : unitaryCentralizer σ γ => ((t : σ.unitary) : GeneralLinear n E)) =
      m.map (fun c : twistedCentralizer σ.inverseUnits.toMonoidHom y => (c : GeneralLinear n E)) := by
  have hγ' : σ.unitary.subtype γ = 1⁻¹ * p * 1 := by rw [hγ]; group
  let Ψ := fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ hγ'
  have hg : Measurable
      (fun t : unitaryCentralizer σ γ => ((t : σ.unitary) : GeneralLinear n E)) :=
    (continuous_subtype_val.comp continuous_subtype_val).measurable
  have hf : Measurable (Ψ : _ → unitaryCentralizer σ γ) := Ψ.continuous.measurable
  refine (Measure.map_map (μ := m) hg hf).trans ?_
  congr 1
  funext c
  have h := fibreCentralizerConjEquiv_apply hθ hp hC hy hj hrange hjθ hγ' c
  exact h.trans (by group)

/-- **Stable fibre matching from association.** Let `σ` be an involution of `M_n(E)` over `k`,
`θ(g) = σ(g)⁻¹` on `GL_n(E)` and `U` the unitary group of `σ`. If `φ` and `f` are associated for
`μG` and `μU`, then they match stably on the fibre `{y | y θ(y) = p}` at every regular semisimple
`θ`-fixed point `p` whose centralizer is commutative, for every point of the fibre, all
representatives and all conjugating elements. -/
theorem isStableFibreMatching_of_isAssociated {μG : Measure (GeneralLinear n E)}
    {μU : Measure σ.unitary} {φ : GeneralLinear n E → ℂ} {f : σ.unitary → ℂ}
    (hA : IsAssociated σ μG μU φ f) {p : GeneralLinear n E}
    {hθ : ∀ c, σ.inverseUnits.toMonoidHom (σ.inverseUnits.toMonoidHom c) = c}
    {hp : σ.inverseUnits.toMonoidHom p = p}
    {hC : ∀ c d : GeneralLinear n E, Commute c p → Commute d p → Commute c d}
    {hj : IsEmbedding σ.unitary.subtype}
    {hrange : ∀ c, σ.inverseUnits.toMonoidHom c = c → ∃ u, σ.unitary.subtype u = c}
    {hjθ : ∀ u, σ.inverseUnits.toMonoidHom (σ.unitary.subtype u) = σ.unitary.subtype u}
    (hreg : IsRegularSemisimple p)
    {y₀ : GeneralLinear n E} (hy₀ : y₀ ∈ twistedNormFibre σ.inverseUnits.toMonoidHom p)
    (rD : ConjugacyRepresentatives σ.inverseUnits.toMonoidHom
      (twistedNormFibre σ.inverseUnits.toMonoidHom p))
    (rU : ConjugacyRepresentatives (MonoidHom.id σ.unitary)
      (conjugateStableSet σ.unitary.subtype p))
    (gU : Fin rU.count → GeneralLinear n E)
    (hgU : ∀ l, σ.unitary.subtype (rU.rep l : σ.unitary) = (gU l)⁻¹ * p * gU l) :
    IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU μG μU φ f := by
  classical
  intro mC _ _ ν ν' hν hν'
  obtain ⟨γ, hγ⟩ := hrange p hp
  have hγp : ((γ : σ.unitary) : GeneralLinear n E) = p := hγ
  have hγ' : σ.unitary.subtype γ = 1⁻¹ * p * 1 := by rw [hγ]; group
  let Ψ₀ := fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ hγ'
  let μγ := fibreUnitaryCentralizerMeasure σ hθ hp hC hy₀ hj hrange hjθ hγ mC
  have : μγ.IsHaarMeasure := Ψ₀.isHaarMeasure_map mC
  have : μγ.IsMulRightInvariant := isMulRightInvariant_map Ψ₀ mC
  have hμγ : μγ.map (fun t : unitaryCentralizer σ γ => ((t : σ.unitary) : GeneralLinear n E)) =
      mC.map (fun c : twistedCentralizer σ.inverseUnits.toMonoidHom y₀ =>
        (c : GeneralLinear n E)) :=
    map_fibreUnitaryCentralizerMeasure σ hθ hp hC hy₀ hj hrange hjθ hγ mC
  -- the unitary stable class
  let Φ (l : Fin rU.count) := fibreCentralizerConjEquiv hθ hp hC hy₀ hj hrange hjθ (hgU l)
  let M : UnitaryStableClass σ μU γ μγ :=
    { size := rU.count
      representatives := fun l => (rU.rep l : σ.unitary)
      stablyConjugate := fun l => by
        rw [isConj_iff]
        refine ⟨(gU l)⁻¹, ?_⟩
        have h := hgU l
        change _ = σ.unitary.subtype (rU.rep l : σ.unitary)
        rw [h, hγp]
        group
      distinct := fun i i' hii' hc => by
        apply hii'
        apply rU.distinct
        obtain ⟨c, hc⟩ := isConj_iff.1 hc
        exact ⟨c⁻¹, Subgroup.mem_top _, by rw [inv_inv, MonoidHom.id_apply]; exact hc⟩
      exhaustive := fun γ' hγ' => by
        obtain ⟨c, hc⟩ := isConj_iff.1 hγ'
        have hmem : γ' ∈ conjugateStableSet σ.unitary.subtype p :=
          ⟨c⁻¹, by rw [inv_inv, ← hγp]; exact hc.symm⟩
        obtain ⟨i, x, -, hx⟩ := rU.covers ⟨γ', hmem⟩
        refine ⟨i, isConj_iff.2 ⟨x⁻¹, ?_⟩⟩
        rw [inv_inv]
        exact hx
      orbit := fun l =>
        { centralizer := Measure.map (Φ l) mC
          haar := (Φ l).isHaarMeasure_map mC
          rightInvariant := isMulRightInvariant_map (Φ l) mC
          transport := by
            refine ⟨(gU l)⁻¹, ?_, ?_⟩
            · have h := hgU l
              change (gU l)⁻¹⁻¹ * σ.unitary.subtype (rU.rep l : σ.unitary) * (gU l)⁻¹ = _
              rw [h, hγp]
              group
            · have hg : Measurable (fun t : unitaryCentralizer σ (rU.rep l : σ.unitary) =>
                  (gU l)⁻¹⁻¹ * ((t : σ.unitary) : GeneralLinear n E) * (gU l)⁻¹) :=
                ((continuous_const.mul
                  (continuous_subtype_val.comp continuous_subtype_val)).mul
                  continuous_const).measurable
              have hf : Measurable (Φ l : _ → unitaryCentralizer σ (rU.rep l : σ.unitary)) :=
                (Φ l).continuous.measurable
              rw [hμγ]
              refine (Measure.map_map hg hf).trans ?_
              congr 1
              funext c
              have h := fibreCentralizerConjEquiv_apply hθ hp hC hy₀ hj hrange hjθ (hgU l) c
              change (gU l)⁻¹⁻¹ * σ.unitary.subtype ((Φ l c : σ.unitary)) * (gU l)⁻¹ = _
              rw [h]
              group
          quotient := ν' l
          compatible := hν' l } }
  -- the twisted stable class
  let M' : TwistedStableClass σ μG γ μγ :=
    { size := rD.count
      representatives := fun i => (rD.rep i : GeneralLinear n E)
      norm := fun i => by
        have h : σ.twistedNorm (rD.rep i : GeneralLinear n E) = p := (rD.rep i).2
        rw [h, hγp]
      distinct := fun i i' hii' h => hii' (rD.distinct i i' h)
      exhaustive := fun δ hδ => by
        obtain ⟨c, hc⟩ := isConj_iff.1 hδ
        have hmem : twistedConj σ.inverseUnits c⁻¹ δ ∈
            twistedNormFibre σ.inverseUnits.toMonoidHom p := by
          change σ.twistedNorm (twistedConj σ.inverseUnits c⁻¹ δ) = p
          rw [AlgebraInvolution.twistedNorm_twistedConj, inv_inv, hc, hγp]
        obtain ⟨i, x, -, hx⟩ := rD.covers ⟨_, hmem⟩
        refine ⟨i, x * c, Subgroup.mem_top _, ?_⟩
        change twistedConj σ.inverseUnits.toMonoidHom x _ = twistedConj σ.inverseUnits c⁻¹ δ at hx
        change twistedConj σ.inverseUnits.toMonoidHom (x * c) _ = δ
        rw [← twistedConj_mul, hx]
        change twistedConj σ.inverseUnits.toMonoidHom c
          (twistedConj σ.inverseUnits.toMonoidHom c⁻¹ δ) = δ
        rw [twistedConj_mul, inv_mul_cancel, twistedConj_one]
      orbit := fun i =>
        { centralizer := transportOrbitSubgroupMeasure
            (twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD.rep i).2 hy₀) mC
          haar := transportOrbitSubgroupMeasure_isHaarMeasure _ _
          rightInvariant := transportOrbitSubgroupMeasure_isMulRightInvariant _ _
          transport := by
            refine ⟨1, ?_, ?_⟩
            · have h : σ.twistedNorm (rD.rep i : GeneralLinear n E) = p := (rD.rep i).2
              rw [h, hγp]
              group
            · rw [hμγ]
              have h := map_transportOrbitSubgroupMeasure
                (H' := thetaCentralizer σ (rD.rep i : GeneralLinear n E))
                (twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC (rD.rep i).2 hy₀) mC
                (fun x : GeneralLinear n E => 1⁻¹ * id x * 1)
              exact h.trans (by simp only [inv_one, one_mul, mul_one, id_eq])
          quotient := ν i
          compatible := hν i } }
  have hNy : IsConj (σ.twistedNorm y₀) (γ : GeneralLinear n E) := by
    have h : σ.twistedNorm y₀ = p := hy₀
    rw [h, hγp]
  have hmain := (hA γ (by rw [hγp]; exact hreg) μγ M).2 y₀ hNy M'
  exact hmain.symm

end Model

end Langlands.Shimura.HarrisClozel
