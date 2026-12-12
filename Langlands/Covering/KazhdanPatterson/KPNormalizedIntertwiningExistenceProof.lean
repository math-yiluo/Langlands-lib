import Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannProof
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceAdelicSplitting
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank
import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsProof
import Langlands.Covering.KazhdanPatterson.KPSelectedArchimedeanGridNormalization
import Langlands.Covering.KazhdanPatterson.KPStarSelectedPlaceContinuation

/-! # Existence of normalized Kazhdan–Patterson intertwining operators -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3500000

namespace Langlands.KazhdanPatterson

open Filter NumberField Set _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

private theorem selectedCoverPlaces_finitePlacesOf {K : Type u} [Field K] [NumberField K]
    (S : Finset (KTheory.NumberFieldPlace K))
    (hS : kpSelectedCoverPlaces (∅ : Finset (Langlands.Global.FinitePlace K)) ⊆ S) :
    kpSelectedCoverPlaces (finitePlacesOf S) = S := by
  ext v
  cases v with
  | inl v => exact Finset.inl_mem_disjSum.trans mem_finitePlacesOf
  | inr v =>
    have hin : (Sum.inr v : KTheory.NumberFieldPlace K) ∈
        kpSelectedCoverPlaces (∅ : Finset (Langlands.Global.FinitePlace K)) :=
      Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
    exact ⟨fun _ => hS hin, fun _ => Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩

/-- The normalized intertwining family exists for the Weil Hilbert symbol cover. -/
theorem kpNormalizedIntertwiningExistence : KPNormalizedIntertwiningExistenceStatement.{u} := by
  intro K _ _ n _ hζ r
  by_cases hr : r < 2
  · let : Subsingleton (Fin r) := ⟨fun i j => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)⟩
    intro c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε _ μ _
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
    let hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
    let hA (a : rootsOfUnity n K) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    let p := kpNumberFieldAdelicProjection D
    let : TopologicalSpace D.cocycle.Extension := D.adelicTopology
    refine ⟨fun _ f g => f g, ?_⟩
    intro ω l _ _ χ _ Λ Λ' _ _ w f _ F hF g
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    refine ⟨((differentiable_borelHeightCharacter t).mul (differentiable_const (f g))).differentiableOn.congr
      (fun ν _ => hF ν g t ht), ?_⟩
    intro ν _ _
    obtain rfl : w = 1 := Subsingleton.elim _ _
    have hroots : (Finset.univ.filter (fun ij : Fin r × Fin r =>
        ij.1 < ij.2 ∧ (1 : Equiv.Perm (Fin r)) ij.2 < (1 : Equiv.Perm (Fin r)) ij.1)) = ∅ := by
      ext ij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h.1.ne (Subsingleton.elim _ _)
    simp only [hroots, Finset.prod_empty, one_mul, borelIntertwiningIntegral_one]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hr)
    have hm' : r = m + 2 := by omega
    clear hm
    subst r
    intro c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε μA hμA
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
    let hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
    let hA (a : rootsOfUnity n K) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    let p := kpNumberFieldAdelicProjection D
    let : TopologicalSpace D.cocycle.Extension := D.adelicTopology
    let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
    change ∃ N, IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μA N
    have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
    have hSplit (v : {v : NumberField.InfinitePlace K // v.IsComplex}) :
        ∃ q : GeneralLinear (m + 2) ℂ →* D.cocycle.Extension, Continuous q ∧
          ∀ x, p (q x) = (ArchimedeanPlaceModel.ofIsComplex v.property).inclusion (m + 2) x :=
      kpComplexPlaceAdelicSplitting hζ c hc ρ hJ s hs v.property (hcoeff (.inr v.val)) hp
    have hSelected : WeilHilbertSymbol.KPStarSelectedPlaceContinuationStatement
        hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA := by
      intro ω l hω hl χ hχ H hH Hs Q hQ hcH hT χStar hχStar μ hμ hμinv w f hf a x ha hB ψ
      let := hμ
      have hμfin : IsFiniteMeasure μ := inferInstance
      have ha₀ : p (D.coverMap a) = permutation (m + 2) (Adeles K) w⁻¹ := by
        have ha' : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ := ha
        have hpw : p (σ (GroupScheme.GeneralLinear.permGL K w)) = permutation (m + 2) (Adeles K) w :=
          (hσ _).trans (by rw [permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation])
        rw [ha', map_inv, hpw, map_inv]
      refine ⟨kpSelectedCoverPlaces (∅ : Finset (Langlands.Global.FinitePlace K)), ?_⟩
      intro S hS _ _ _ hfact
      generalize hF : finitePlacesOf S = F
      have he := selectedCoverPlaces_finitePlacesOf S hS
      rw [hF] at he
      subst S
      obtain ⟨φ, Φ, hΦ, hψ⟩ := hfact
      have hArch (z : ∀ q : F, (D.localCocycle (.inl q.val)).Extension) :
          HasKPSelectedArchimedeanGridContinuation D hA F l χ w ψ a x z := by
        have hInd := (kpStarArchimedeanGridSection D c hOpen hπ hA σ hσ H hH hQ hcH hT χStar ω
          hχStar μ hμfin hμinv f hf (D.coverMap (kpSelectedFiniteGridLift D F z))).1
        exact kpSelectedArchimedeanGridNormalization D hA hOpen hπ c σ hσ hζ hSplit ε ω l χ
          hω hl hχ F ψ w a x ha₀ z hInd
      exact WeilHilbertSymbol.kpStarSelectedGridContinuation hζ c hc ρ hcoeff hJ s hs hOpen hπ σ hσ ε
        μA hμA hε ω l hω hl χ hχ H hH hQ hcH hT χStar hχStar μ hμfin hμinv w f hf a x ha
        F φ Φ (fun q hq => (hΦ q hq).2.1) hψ hArch
    have hStar := WeilHilbertSymbol.kpNormalizedFlatStarIntertwining_of_selectedPlaces
      hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε hμA hε (show 2 ≤ m + 2 by omega) hSelected
    have hSvN := kpAdelicStoneVonNeumann.{u} K n hζ (m + 2) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
    have hFact := kpFactorizableSectionsStatement_holds.{u} K n hζ (m + 2) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
    let T := kpAdelicTorusPreimage D
    let R := kpRationalPowerCenterSubgroup D c σ
    let P := kpPowerCenterPreimage D c
    have hSmax : T ⊓ Subgroup.centralizer (R : Set D.cocycle.Extension) = R :=
      kpAdelicTorusMaximalAbelian.2 K n hζ (m + 2) c hc ρ J hJ s hs hcoeff hTor
    have hskew (a b : _root_.IdeleGroup K) :
        (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
      simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
    have hPcent (a : D.cocycle.Extension) (ha : a ∈ P) (b : D.cocycle.Extension) (hb : b ∈ T) :
        a * b = b * a := by
      refine kpPowerCenterPreimage_central D c (ideleHilbertPairing hζ)⁻¹ hskew hA ?_ ha hb
      intro x y t w hx hy
      exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
        (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy
    have hdecomp := WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs hcoeff
    exact exists_isKPNormalizedIntertwiningFamily_of_flat D c hOpen hπ hA σ hσ ε
      (kpNormalizedFlatIntertwining_of_star D c hOpen hπ hA σ hσ ε hμA hSvN hFact hε hSmax hPcent hdecomp hStar)

end Langlands.KazhdanPatterson
