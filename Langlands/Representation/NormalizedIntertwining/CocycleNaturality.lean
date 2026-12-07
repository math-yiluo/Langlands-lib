import Langlands.Representation.NormalizedIntertwining.CocycleIdentity
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.Parabolic.InducedMapSurjectivity

/-! # Naturality of unnormalized intertwining integrals -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel.UnramifiedOperatorFamily Set

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} {B : BlockShape N} {T : F.TopologicalData}
  {π ρ : Blocks.{uF, uV} T B}

variable (f : letI := T.topology
  ∀ k, (π k).representation.IntertwiningMap (ρ k).representation)

private def embeddedBlockMap (s : Fin B.length → ℂ) :
    letI := T.topology
    letI := isTopologicalRing T
    (embeddedInducing T B π s).representation.IntertwiningMap
      (embeddedInducing T B ρ s).representation :=
  letI := T.topology
  letI := isTopologicalRing T
  SmoothRep.hom ((Parabolic.productToEmbeddedLevi B).map (FiniteTensor.externalFunctor.map
    (fun k => SmoothRep.ofHom
      (twistIntertwining (T.determinantComplexPower (B.size k) (s k)) (f k)))))

private theorem tensorReindex_blockMap (τ : Equiv.Perm (Fin B.length))
    (v : BlockTensor T B π) :
    tensorReindex ρ τ (PiTensorProduct.map (fun k => (f k).toLinearMap) v) =
      PiTensorProduct.map (fun k => (f (τ⁻¹ k)).toLinearMap) (tensorReindex π τ v) := by
  let A := (tensorReindex ρ τ).toLinearMap.comp (PiTensorProduct.map (fun k => (f k).toLinearMap))
  let D := (PiTensorProduct.map (fun k => (f (τ⁻¹ k)).toLinearMap)).comp
    (tensorReindex π τ).toLinearMap
  have h : A = D := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change (PiTensorProduct.reindex ℂ (fun k => (ρ k : Type uV)) τ)
        (PiTensorProduct.map (fun k => (f k).toLinearMap) (PiTensorProduct.tprod ℂ x)) =
      PiTensorProduct.map (fun k => (f (τ.symm k)).toLinearMap)
        ((PiTensorProduct.reindex ℂ (fun k => (π k : Type uV)) τ) (PiTensorProduct.tprod ℂ x))
    simp only [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
  exact DFunLike.congr_fun h v

set_option maxHeartbeats 4000000 in
/-- Weak integration in inversion coordinates commutes with a map of the inducing
blocks. This uses pullback of a smooth dual functional along the embedded Levi map. -/
theorem intertwiningIntegral_natural
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (τ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    {A : InducedMap T B π s (permutedBlocks τ π) (permutedParameter τ s)}
    {D : InducedMap T B ρ s (permutedBlocks τ ρ) (permutedParameter τ s)} :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsIntertwiningIntegral μ τ π s A → IsIntertwiningIntegral μ τ ρ s D →
    (inducedBlockMap (π := permutedBlocks τ π) (π' := permutedBlocks τ ρ)
        (fun k => f (τ⁻¹ k)) (permutedParameter τ s)).comp A =
      D.comp (inducedBlockMap f s) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro hA hD
  let M := B.leviSubgroup F.Carrier
  let : LocallyCompactSpace M := (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : NonarchimedeanGroup M :=
    Aubert.General.CorrectedFiltration.nonarchimedeanGroup_of_isInducing M.subtype
      Topology.IsInducing.subtypeVal
  let hcofinal := Aubert.General.compactOpenCofinal_of_nonarchimedean M
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let π' := permutedBlocks τ π
  let ρ' := permutedBlocks τ ρ
  let t := permutedParameter τ s
  let x := inducedEval (π := π') (s := t) (A v) g
  let y := inducedEval (π := ρ') (s := t) (D (inducedBlockMap f s v)) g
  have hm := (intertwiningIntegral_coordinates μ τ π s hA v g).map (embeddedBlockMap f s)
  have hn := intertwiningIntegral_coordinates μ τ ρ s hD (inducedBlockMap f s v) g
  have he := SmoothWeakIntegral.HasIntegral.unique
    (ρ := (embeddedInducing T B ρ s).representation)
    hcofinal (embeddedInducing T B ρ s).isSmooth hm hn
  change
      PiTensorProduct.map (fun k => (f k).toLinearMap) ((tensorReindex π τ).symm x) =
        (tensorReindex ρ τ).symm y at he
  have h := congrArg (tensorReindex ρ τ) he
  rw [tensorReindex_blockMap f τ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h

private def blockMapFamily : RationalFamily π ρ id id where
  den := 1
  den_ne_zero := ⟨0, one_ne_zero⟩
  chartNumerator := fun _ => compactBlockMap f
  chartNumerator_polynomial := by
    let := T.topology
    exact isPolynomialOperatorOn_const (compactBlockMap f)
  num := inducedBlockMap f
  chart _ _ := rfl

private def postcompBlockMap {ι : Type} [Fintype ι] {B₀ : BlockShape N}
    {π₀ : Blocks.{uF, uV} T B₀} {θ : (ι → ℂ) → Fin B₀.length → ℂ}
    {θ' : (ι → ℂ) → Fin B.length → ℂ} (P : RationalFamily π₀ π θ θ') :
    RationalFamily π₀ ρ θ θ' where
  den := P.den
  den_ne_zero := P.den_ne_zero
  chartNumerator χ := (compactBlockMap f).comp (P.chartNumerator χ)
  chartNumerator_polynomial := by
    let := T.topology
    exact P.chartNumerator_polynomial.postcomp (compactBlockMap f)
  num s := (inducedBlockMap f (θ' s)).comp (P.num s)
  chart s v := by
    change (compactBlockMap f) (compactRestriction (P.num s v)) =
      (compactBlockMap f) (P.chartNumerator (parameterPoint T s) (compactRestriction v))
    rw [P.chart]

set_option maxHeartbeats 4000000 in
/-- The two paths in the naturality square for unnormalized intertwining operators
agree after clearing denominators. -/
theorem unnormalizedPresentation_natural
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (τ : Equiv.Perm (Fin B.length))
    (P : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (Q : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ)) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsUnnormalizedPresentation μ τ π P → IsUnnormalizedPresentation μ τ ρ Q →
      ∀ s, P.denAt s • (Q.num s).comp (inducedBlockMap f s) =
        Q.denAt s • (inducedBlockMap (π := permutedBlocks τ π) (π' := permutedBlocks τ ρ)
          (fun k => f (τ⁻¹ k)) (permutedParameter τ s)).comp (P.num s) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  rintro ⟨a, hP⟩ ⟨b, hQ⟩ s
  let C := blockMapFamily f
  let R := postcompBlockMap (π := permutedBlocks τ π) (ρ := permutedBlocks τ ρ)
    (fun k => f (τ⁻¹ k)) P
  let c := max a b
  have hC (t : Fin B.length → ℂ) : C.denAt t = 1 := rfl
  have hR (t : Fin B.length → ℂ) : R.denAt t = P.denAt t := rfl
  have h (t : Fin B.length → ℂ) (ht : t ∈ convergenceRegion B.length c) :
      R.denAt t • (Q.num (id t)).comp (C.num t) =
        (C.denAt t * Q.denAt (id t)) • R.num t := by
    have hc (ij : Fin B.length × Fin B.length) (hij : ij ∈ permutationInversions B.length τ) :
        c < (t ij.1 - t ij.2).re :=
      ht ij.1 ij.2 ((mem_permutationInversions_iff _ _ _).1 hij).1
    obtain ⟨hPr, hPi⟩ := hP t fun ij hij => (le_max_left a b).trans_lt (hc ij hij)
    obtain ⟨hQr, hQi⟩ := hQ t fun ij hij => (le_max_right a b).trans_lt (hc ij hij)
    apply cleared_of_value_comp (L := id) (P₁ := C) (Q := Q) (P₃ := R)
    · change C.denAt t ≠ 0
      rw [hC]
      exact one_ne_zero
    · exact hQr
    · exact hPr
    · have hCv : C.value t = inducedBlockMap f t := by
        rw [RationalFamily.value, hC, inv_one, one_smul]
        rfl
      rw [hCv]
      change (Q.value t).comp (inducedBlockMap f t) = (P.denAt t)⁻¹ • R.num t
      have h := intertwiningIntegral_natural f μ τ t hPi hQi
      rw [RationalFamily.value, Representation.IntertwiningMap.comp_smul] at h
      exact h.symm
  have he := comp_eq_of_eqOn_open id (ContinuousLinearMap.id ℂ _) (fun _ => rfl) C Q R
    (isOpen_convergenceRegion B.length c) (convergenceRegion_nonempty B.length c) h s
  rw [hR, hC, one_mul] at he
  exact he

/-- At common regular parameters the unnormalized operators commute with the maps
induced by the given block intertwiners. -/
theorem unnormalizedPresentation_value_natural
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (τ : Equiv.Perm (Fin B.length))
    (P : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (Q : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ))
    (s : Fin B.length → ℂ) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsUnnormalizedPresentation μ τ π P → IsUnnormalizedPresentation μ τ ρ Q →
      P.IsRegularAt s → Q.IsRegularAt s →
        (Q.value s).comp (inducedBlockMap f s) =
          (inducedBlockMap (π := permutedBlocks τ π) (π' := permutedBlocks τ ρ)
            (fun k => f (τ⁻¹ k)) (permutedParameter τ s)).comp (P.value s) := by
  intro hP hQ hPr hQr
  have he := unnormalizedPresentation_natural f μ τ P Q hP hQ s
  have h := congrArg (fun A => (P.denAt s * Q.denAt s)⁻¹ • A) he
  have hp : P.denAt s ≠ 0 := hPr
  have hq : Q.denAt s ≠ 0 := hQr
  have hleft : (P.denAt s * Q.denAt s)⁻¹ * P.denAt s = (Q.denAt s)⁻¹ := by field_simp
  have hright : (P.denAt s * Q.denAt s)⁻¹ * Q.denAt s = (P.denAt s)⁻¹ := by field_simp
  simpa only [smul_smul, hleft, hright, RationalFamily.value,
    Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.comp_smul] using h

/-- The permutation-indexed identity commutes with the maps induced by block intertwiners. -/
theorem inducedIdentity_natural (τ : Equiv.Perm (Fin B.length)) (hτ : τ = 1)
    (s : Fin B.length → ℂ) :
    (inducedBlockMap (π := permutedBlocks τ π) (π' := permutedBlocks τ ρ)
        (fun k => f (τ⁻¹ k)) (permutedParameter τ s)).comp (inducedIdentity π s hτ) =
      (inducedIdentity ρ s hτ).comp (inducedBlockMap f s) := by
  subst τ
  rfl

set_option maxHeartbeats 6000000 in
/-- A scalar identity for two opposite unnormalized operators descends through a
surjection on each inducing block at parameters where all four presentations are regular. -/
theorem unnormalizedScalar_of_quotient
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology))
    (τ : Equiv.Perm (Fin B.length)) (hτ : τ * τ = 1)
    (P₁ : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (Q₁ : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ))
    (P₂ : RationalFamily (permutedBlocks τ π)
      (permutedBlocks (B := permutedShape B τ) τ (permutedBlocks τ π)) id
      (permutedParameter (B := permutedShape B τ) τ))
    (Q₂ : RationalFamily (permutedBlocks τ ρ)
      (permutedBlocks (B := permutedShape B τ) τ (permutedBlocks τ ρ)) id
      (permutedParameter (B := permutedShape B τ) τ))
    (s : Fin B.length → ℂ) (c : ℂ) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    let t := permutedParameter τ s
    (∀ i, Function.Surjective (f i)) →
    IsUnnormalizedPresentation μ τ π P₁ → IsUnnormalizedPresentation μ τ ρ Q₁ →
    IsUnnormalizedPresentation (B := permutedShape B τ) μ τ (permutedBlocks τ π) P₂ →
    IsUnnormalizedPresentation (B := permutedShape B τ) μ τ (permutedBlocks τ ρ) Q₂ →
    P₁.IsRegularAt s → Q₁.IsRegularAt s → P₂.IsRegularAt t → Q₂.IsRegularAt t →
    c • (P₂.value t).comp (P₁.value s) = inducedIdentity π s hτ →
    c • (Q₂.value t).comp (Q₁.value s) = inducedIdentity ρ s hτ := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro t
  let g (i : Fin (permutedShape B τ).length) := f (τ⁻¹ i)
  intro hf hP₁ hQ₁ hP₂ hQ₂ hPr₁ hQr₁ hPr₂ hQr₂ hscalar
  have h₁ := unnormalizedPresentation_value_natural f μ τ P₁ Q₁ s hP₁ hQ₁ hPr₁ hQr₁
  have h₂ := unnormalizedPresentation_value_natural (B := permutedShape B τ)
    (π := permutedBlocks τ π) (ρ := permutedBlocks τ ρ) g μ τ P₂ Q₂ t hP₂ hQ₂ hPr₂ hQr₂
  have hid := inducedIdentity_natural f (τ * τ) hτ s
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := inducedBlockMap_surjective f hf s v
  rw [← hw]
  change c • (Q₂.value t) ((Q₁.value s) (inducedBlockMap f s w)) =
    (inducedIdentity ρ s hτ) (inducedBlockMap f s w)
  have h₁w := DFunLike.congr_fun h₁ w
  have h₂w := DFunLike.congr_fun h₂ (P₁.value s w)
  have hidw := DFunLike.congr_fun hid w
  have hsw := DFunLike.congr_fun hscalar w
  simp only [Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.smul_apply]
    at h₁w h₂w hidw hsw
  rw [h₁w, h₂w, ← map_smul, hsw]
  exact hidw

end Langlands.NormalizedIntertwining
