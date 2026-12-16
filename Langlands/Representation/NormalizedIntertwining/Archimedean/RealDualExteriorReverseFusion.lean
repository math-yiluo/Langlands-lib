import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorRefinement
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentOppositeQuotients

/-! # Embeddings through the reflected bottom cut -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open HarishChandraPair LeviTensor
open scoped TensorProduct
open private surjection_of_heq from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction
open private bottomFusionLengths bottomFusionRank bottomFusionBlocks_isSegmentQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem blockTranspose {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B)
    (s : Fin B.length → ℂ) (J : Block ℝ N)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ HasBlockHermitianPairing (π i) (π i))
    (hJ : HasBlockHermitianPairing J J)
    (hq : ∃ p : coefficientIntertwiners (inducedRep π (fun i => -star (s i)))
      (inducedLie π (fun i => -star (s i))) J.gkRep J.gkLie, Function.Surjective p.val) :
    ∃ E : coefficientIntertwiners J.gkRep J.gkLie (inducedRep π s) (inducedLie π s),
      Function.Injective E.val := by
  obtain ⟨p,hp⟩ := hq
  obtain ⟨QV, hVL, hVR, hVK, hVLie⟩ :=
    exists_inducedHermitianPairing (realCompactFactor N) π π (fun i => (hπ i).2) s
  obtain ⟨QW, hWL, _, hWK, hWLie⟩ := hJ
  have hAdm := isAdmissibleGKModule_inducedRep (π := π) (fun i => -star (s i))
    (fun i => (hπ i).1.2)
  obtain ⟨S, hS, _, hK, hLie⟩ := exists_injective_hermitianTranspose QV QW
    (kFiniteRep_isFiniteVector _ _) (kFiniteRep_isFiniteVector _ _) (kFiniteRep_isFiniteVector _ _)
    (kFiniteRep_continuous (inducedSpace π (fun i => -star (s i))) (fun _ hf => hf.1) _)
    hAdm hVL hVR hWL hVK hWK hVLie hWLie
    p.1 hp (fun k v => p.2 (Sum.inl k) v) (fun X v => p.2 (Sum.inr (1 ⊗ₜ X)) v)
  refine ⟨⟨S, ?_⟩, hS⟩
  rintro (k | X) v
  · exact hK k v
  · exact hLie X v

private theorem centeredPairing {N k : ℕ} {hn : (k+1)*2 = N} {δ : Block ℝ 2} {J : Block ℝ N}
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t)
    (hJ : IsSegmentQuotient J δ k (by decide) hn (-(k : ℝ)/2)) : HasBlockHermitianPairing J J := by
  refine segmentQuotientHermitianDual.1 2 (by decide) δ hδ.1 hδ.2 k N hn _ J J hJ ?_
  rw [show -(-(k : ℝ)/2) - k = -(k : ℝ)/2 by ring]
  exact hJ

private theorem revShift (k : ℕ) (i : Fin (k+1)) :
    descendingShift k i = -star (descendingShift k (Fin.revPerm⁻¹ i)) := by
  have hi : (i.rev.val : ℝ) + i.val = k := by
    exact_mod_cast (show i.rev.val + i.val = k by rw [Fin.val_rev]; omega)
  change descendingShift k i = -star (descendingShift k i.rev)
  rw [descendingShift,descendingShift,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_neg,Complex.ofReal_inj]
  linear_combination -hi

/-- Outer shifts on the reflected bottom induction, in head-singleton order. -/
def reflectedBottom (k : ℕ) (i : Fin 2) : ℂ := -star (segmentBottomFusionParameter k i)

private theorem reflect_twice (k : ℕ) :
    (fun i : Fin (segmentBottomFusionShape 1 k).length => -star (reflectedBottom k i)) =
      segmentBottomFusionParameter k := by
  funext i
  simp [reflectedBottom]

/-- The centered quotient embeds in the reflected partial induction, which
itself embeds in the ascending fine induction. -/
def RealDualExteriorReverseFusion : Prop :=
  ∀ (k : ℕ) (δ : Block ℝ 2) (I : Block ℝ ((k+1)*2))
    (J : Block ℝ (∑ i, (bottomFusionLengths k i + 1)*2)),
    (δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    IsSegmentQuotient I δ k (by decide) rfl (-(k : ℝ)/2) →
    IsSegmentQuotient J δ (k+1) (by decide) (bottomFusionRank 1 k) (-((k+1 : ℕ) : ℝ)/2) →
    let B := repeatedShape (k+1) 2 (by decide) (bottomFusionRank 1 k)
    let ρ : Blocks ℝ B := fun _ => δ
    let π := segmentBottomFusionBlocks I δ
    (∃ E : coefficientIntertwiners J.gkRep J.gkLie (inducedRep π (reflectedBottom k))
      (inducedLie π (reflectedBottom k)), Function.Injective E.val) ∧
    (∃ F : InducedMap π (reflectedBottom k) (permutedBlocks Fin.revPerm ρ)
      (permutedParameter Fin.revPerm (descendingShift (k+1))), Function.Injective F.val)

#check RealDualExteriorReverseFusion

theorem realDualExteriorReverseFusion : RealDualExteriorReverseFusion := by
  intro k δ I J hδ hI hJ B ρ π
  have hπ (i : Fin 2) : (π i).IsIrreducibleAdmissible ∧ HasBlockHermitianPairing (π i) (π i) := by
    have h := bottomFusionBlocks_isSegmentQuotient hδ.1 hI i
    exact ⟨h.1,centeredPairing hδ h⟩
  constructor
  · apply blockTranspose π _ J hπ (centeredPairing hδ hJ)
    rw [reflect_twice]
    exact centeredSegmentBottomFusion.1 1 k δ I J hδ hI hJ
  · let B' := permutedShape B Fin.revPerm
    let ρ' := permutedBlocks Fin.revPerm ρ
    let s' := permutedParameter (B := B) Fin.revPerm (descendingShift (k+1))
    obtain ⟨t,ht⟩ := hδ.2
    refine inducedHermitianTranspose.1 _ B' _ ρ' ρ' π π
      (fun _ => ⟨hδ.1,hδ.1,realDiscreteSeries_hasSelfPairing hδ.1 ht⟩)
      (fun i => ⟨(hπ i).1,(hπ i).1,(hπ i).2⟩) s' (reflectedBottom k) ?_
    refine Eq.mpr (congrArg (fun t => ∃ p : InducedMap ρ' (fun j => -star (s' j)) π t,
      Function.Surjective p.1) (reflect_twice k)) ?_
    refine surjection_of_heq (B := B) (δ := ρ) (s := descendingShift (k+1)) ?_ ?_ ?_
      (realDualExteriorRefinement k δ I hδ.1 hI).2
    · exact BlockShape.ext_of_size rfl fun _ => rfl
    · exact HEq.rfl
    · exact heq_of_eq (funext (revShift (k+1)))

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
