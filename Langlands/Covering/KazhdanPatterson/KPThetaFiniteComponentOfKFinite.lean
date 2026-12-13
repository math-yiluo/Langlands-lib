import Langlands.Covering.KazhdanPatterson.KPResidueAverageIsotypy
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationSmallRank
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalImages

/-! # Finite-place isotypy on smooth sections by compact averaging -/

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

private theorem admissible_intertwiner_image
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (hn : (n : F) ≠ 0) {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
    letI := D.topology
    IsAdmissible (kpPrincipalSeriesIntertwinerImage hn I).obj.representation := by
  let := D.topology
  let V := (Q.principalSeries hn).obj
  have hV : V.IsAdmissible := Q.isAdmissible_principalSeries hn
  unfold SmoothRep.IsAdmissible at hV
  change IsAdmissible (V.subrepresentation I.range).representation
  with_reducible_and_instances
    exact isAdmissible_of_injective (SmoothRep.hom (V.subtype I.range))
      (V.subtype_injective I.range) hV

/-- The compact-finite isotypy theorem implies its smooth analogue. -/
def KPThetaFiniteComponentOfKFinite : Prop :=
  KPThetaFiniteComponentKFiniteStatement.{u} → KPThetaFiniteComponentStatement.{u}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem kpThetaFiniteComponent_of_kFinite : KPThetaFiniteComponentOfKFinite.{u} := by
  intro hcomp K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs
    hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  by_cases hr : Subsingleton (Fin r)
  · as_aux_lemma =>
      let _ : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
      let μ := adeleCovolumeHaar K
      have hμ : IsCovolumeOneAdeleHaar μ := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
      have hK := kpExceptionalGlobalKernelSmallRank D c hOpen hπ hA σ hσ ε μ hr
      have hC := kpEisensteinSmallRankContinuation D c hOpen hπ hA σ hσ ε μ hr
      have hLong := kpExceptionalLongResidueLocalFactorizationStatement_holds K n hζ r c hc ρ J hJ s hs
        hcoeff hTor hOpen hπ ε hε μ hμ
      have hLongNonvanishing := kpExceptionalLongIntertwinerNonvanishing K n hζ r c hc ρ J hJ s hs
        hcoeff hTor hOpen hπ ε μ hε hμ
      have hfac := kpExceptionalResidueLocalFactorizationProperties_of_inputs hζ c hc ρ hJ s hs
        hOpen hπ σ hσ ε hε μ hK hC hLong
      have hnv : KPExceptionalResidueNonvanishingProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε :=
        exists_ne_zero_of_isKPExceptionalResidue D c hOpen hπ hA σ hσ ε μ hK hC hLongNonvanishing
      exact kpThetaFiniteComponentProperties_of_residueInputs hζ c hc ρ hJ s hs hOpen hπ
        σ hσ ε hε hfac hnv
  have hpos : 0 < r := Nat.pos_of_ne_zero (fun e => hr (e.symm ▸ inferInstanceAs (Subsingleton (Fin 0))))
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hdom hmer θ hθ v Dv he P hcenter g hg Uv μ hμ I hI
  have hplace := by
    as_aux_lemma =>
      exact hcomp K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl hexc χ hχ Λ hΛ
        Eis U (fun ν hν f hf => hdom ν hν f hf.1) (fun f hf => hmer f hf.1) θ
        (fun f hf => hθ f hf.1) v Dv he P hcenter g hg μ hμ
  have hiso := by
    with_reducible exact hplace I hI
  let := Dv.topology
  let := Dv.isTopologicalGroup
  let := D.adelicTopology
  with_reducible_and_instances
    have hreal : IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v Dv P g hg I := by
      unfold IsKPFinitePlaceExceptionalRealization
      refine ⟨he, hcenter, μ, hμ, ?_⟩
      with_reducible exact hI
  with_reducible_and_instances
    have hirr := isIrreducible_kpFinitePlaceLocalImage_of_pos hζ c hc ρ hJ s hs ε hε
      hcoeff hpos hexc (v := v) (Dv := Dv) (P := P) (g := g) (hg := hg) (I := I) hreal
  with_reducible_and_instances
    let τ := (kpPrincipalSeriesIntertwinerImage (F := (HeightOneSpectrum.adicAbv K v).Completion)
      (r := r) (n := n) (σ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) (D := Dv)
      (ε := kpFinitePlaceCoefficientCharacter hζ v ε hε) (kpFinitePlace_natCast_ne_zero v)
      (P := P) (Q := P.weylTwist hg) I).obj.representation
  with_reducible_and_instances
    have hadm := admissible_intertwiner_image (F := (HeightOneSpectrum.adicAbv K v).Completion)
      (r := r) (n := n) (σ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) (D := Dv)
      (ε := kpFinitePlaceCoefficientCharacter hζ v ε hε) (kpFinitePlace_natCast_ne_zero v)
      (P := P) (Q := P.weylTwist hg) I
  let j := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
  have hj : Continuous j := by
    let ev := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
    have hs' : Continuous ev.symm := by
      have heq : (ev.symm : _ → _) = (he.homeomorph ev).symm := by
        funext y
        apply ev.injective
        rw [MulEquiv.apply_symm_apply]
        exact ((he.homeomorph ev).apply_symm_apply y).symm
      rw [heq]
      exact (he.homeomorph ev).continuous_symm
    exact (D.continuous_localEmbedding hOpen (.inl v)).comp hs'
  have hinf (x) : AdelicGL.infinite K r (kpNumberFieldAdelicProjection D (j x)) = 1 :=
    infinite_kpNumberFieldAdelicProjection_localEmbedding D v _
  have hcomm (x) (b : infiniteCompactPreimage (kpNumberFieldAdelicProjection D)) :
      Commute (j x) (b : D.cocycle.Extension) := by
    obtain ⟨y, _, hy⟩ := b.property
    have hb := mem_localCommutant_of_eq_ofInfinite D v (w := b.val) (x := y) hy.symm
    exact (D.mem_localCommutant.mp hb) _
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  with_reducible_and_instances
    have : τ.IsIrreducible := hirr
  with_reducible_and_instances
    exact residue_isotypic_of_archimedeanFinite D c hOpen hπ hA σ hσ hpos τ hadm j hj hinf hcomm
      hω hl Eis U hdom hmer Λ hΛm θ hθ hiso

end Langlands.KazhdanPatterson
