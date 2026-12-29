import Langlands.Endoscopy.Generic.SignedTransferRows
import Langlands.Endoscopy.Generic.FiberClassRowsProof
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Analysis.UltrametricMatrixPower
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Rescaling the measured class rows for the signed matrix chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered QuasiSplitUnitary
  MulAction Filter NormedSpace TraceFormula ActionOrbital QuotientIntegration
open scoped _root_.Topology _root_.Matrix.Norms.Elementwise

universe b r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

namespace SignedTransferRows

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
  {X : Type} [TopologicalSpace X] [MulAction H X]

private theorem rebase (x : X) (w : ℂ) (C : Subgroup H) (hC : C = stabilizer H x)
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)] (q : Measure (LeftQuotient C))
    (hc : ∃ (_ : MeasurableSpace C) (_ : BorelSpace C) (_ : MeasurableMul C)
      (m : Measure C) (_ : m.IsHaarMeasure) (_ : m.IsMulRightInvariant), IsCompatible C ν m q)
    (f : SchwartzBruhat X → LeftQuotient C → ℂ) (hi : ∀ φ, Integrable (f φ) q)
    (hmk : ∀ φ (j : H), f φ (Quotient.mk _ j) = φ (j⁻¹ • x)) :
    ∃ A : OrbitTerm ν X, A.x = x ∧ A.weight = w ∧ ∀ φ, A.integral φ = ∫ z, f φ z ∂q := by
  subst C
  have he (φ : SchwartzBruhat X) : orbitFunction H x φ = f φ := by
    funext z
    induction z using Quotient.inductionOn with
    | h j => exact (hmk φ j).symm
  have hi' (φ : SchwartzBruhat X) : Integrable (orbitFunction H x φ) q := he φ ▸ hi φ
  refine ⟨⟨x,w,_,inferInstance,q,hc,hi'⟩,rfl,rfl,fun φ => ?_⟩
  change (∫ z, orbitFunction H x φ z ∂q) = _
  rw [he]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup X] [Module F X] [IsModuleTopology F X]
  [SMulCommClass H F X]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem dilate (A : OrbitTerm ν X) (t : Fˣ) (w : ℂ) :
    ∃ B : OrbitTerm ν X, t ^ 2 • B.x = A.x ∧ B.weight = w ∧
      ∀ φ, B.integral φ = A.integral (scalarDilation (t ^ 2) φ) := by
  let x := (t ^ 2)⁻¹ • A.x
  have hx (j : H) : j • x = (t ^ 2)⁻¹ • (j • A.x) := smul_comm j (((t ^ 2)⁻¹ : Fˣ) : F) A.x
  have he : stabilizer H A.x = stabilizer H x := by
    ext j
    rw [mem_stabilizer_iff, mem_stabilizer_iff, hx]
    exact (MulAction.injective (t ^ 2)⁻¹).eq_iff.symm
  let := A.space
  let := A.borel
  obtain ⟨B,hx',hw,hφ⟩ := rebase x w _ he A.ν A.compatible
    (fun φ => orbitFunction H A.x (scalarDilation (t ^ 2) φ))
    (fun φ => A.integrable _) (fun φ j => congrArg φ (hx j⁻¹).symm)
  refine ⟨B,?_,hw,hφ⟩
  rw [hx']
  exact smul_inv_smul _ _

omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [TopologicalSpace X] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsModuleTopology F X] in
private theorem orbit_iff (t : Fˣ) (x y v : X) (he : t ^ 2 • x = y) :
    t ^ 2 • v ∈ orbit H y ↔ v ∈ orbit H x := by
  subst y
  have h (j : H) : j • (t ^ 2 • x) = t ^ 2 • (j • x) := smul_comm j ((t ^ 2 : Fˣ) : F) x
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j, MulAction.injective (t ^ 2) ((h j).symm.trans hj)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,h j⟩

private theorem row [FiniteDimensional F X] (A : OrbitRow ν X) (t : Fˣ) (d rank : ℕ)
    (hr : Module.finrank F X = d + rank) :
    ∃ term : Fin A.count → OrbitTerm ν X,
      (∀ j, t ^ 2 • (term j).x = (A.term j).x ∧
        (term j).weight = (A.term j).weight / dilationRadius t ^ d) ∧
      ∀ φ, ((dilationRadius t ^ 2) ^ rank)⁻¹ * (OrbitRow.mk A.count term).value φ =
        A.value (regularDilation d t φ) := by
  choose term ht using fun j => dilate (A.term j) t ((A.term j).weight / dilationRadius t ^ d)
  refine ⟨term, fun j => ⟨(ht j).1, (ht j).2.1⟩, fun φ => ?_⟩
  rw [OrbitRow.value, OrbitRow.value, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : dilationRadius t ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')
  obtain ⟨_,hw,hφ⟩ := ht j
  simp only [LinearMap.smul_apply, smul_eq_mul, hw, hφ, regularDilation, map_smul]
  rw [hr, pow_add, ← pow_mul (dilationRadius t) 2 d, mul_comm 2 d, pow_mul]
  field_simp

end SignedTransferRows

open SignedTransferRows

set_option maxHeartbeats 2600000 in
theorem signedTransferRows : SignedTransferRowsStatement.{b,r} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ σ hσ n G H ι X i θ
  let _ : IsModuleTopology F X := isModuleTopologyOfFiniteDimensional
  let _ : MeasurableSpace G := _root_.borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := _root_.borel H
  let _ : BorelSpace H := ⟨rfl⟩
  intro m δ _ _ μ _ _ ν _ _ V e P u ha he hv hexp hf hu
  let L := Matrix (Fin (n+1)) (Fin (n+1)) E
  let ringL : NormedRing L :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup L),
      (inferInstance : Ring L) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F L :=
    { (inferInstance : Algebra F L) with norm_smul_le := fun c B => (norm_smul c B).le }
  have : @CompleteSpace L ringL.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin (n+1) → Fin (n+1) → E))
  let _ : FiniteDimensional F L := FiniteDimensional.trans F E L
  let _ : LocallyCompactSpace X := locallyCompactSpace_of_finiteDimensional F X
  have hθ := continuous_glTwist σ (n+1) hσ σ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hclosed : IsClosed (H : Set G) := by
    convert isClosed_eq hθ continuous_id using 1
    exact Set.ext (fun g => mem_groupOf_iff_fixed σ hσ g)
  let _ : LocallyCompactSpace H := hclosed.locallyCompactSpace
  have hι : Topology.IsClosedEmbedding ι := hclosed.isClosedEmbedding_subtypeVal
  let _ : SecondCountableTopology H := hι.isEmbedding.secondCountableTopology
  have hfix (j : H) : θ (ι j) = ι j := (mem_groupOf_iff_fixed σ hσ _).mp j.property
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hsk (v : X) : signedAdjoint σ (n+1) (i v) = -i v := eq_neg_iff_add_eq_zero.mpr v.property
  have hcomm : SMulCommClass H F X := ⟨fun j a v => hi.injective (by
    simp only [ha, map_smul, mul_smul_comm, smul_mul_assoc])⟩
  have : μ.IsMulRightInvariant := BaseChange.generalLinear_isMulRightInvariant E (n+1) μ
  have : μ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μ
  obtain ⟨h1,hm,hI,_,htw,_⟩ := signedTrace σ hσ (n+1)
  have hnear : ∀ᶠ g in 𝓝 (1 : Lˣ), signedAdjoint σ (n+1) g.val = (g⁻¹).val → g ∈ Set.range ι := by
    filter_upwards with g hg
    rw [htw, Units.val_inj, inv_inj] at hg
    exact ⟨⟨g, (mem_groupOf_iff_fixed σ hσ g).mpr hg⟩,rfl⟩
  have hpos : 0 < m := NNReal.coe_pos.mpr distribHaarChar_pos
  have hd : δ ≠ 0 := (pow_pos hpos _).ne'
  obtain ⟨U,hU,h0,hsub,rows⟩ := fiberClassRows.{0,0,0,0,0,b,r} (F := F) (A := L) μ ν θ ι V δ P u
    (signedAdjoint σ (n+1)) i ι e hθ hι hfix hd hf hu
    (signedAdjoint σ (n+1)).continuous_of_finiteDimensional h1 hI hm hnear hι.injective
    hi.injective hi.continuous (map_zero i) hsk ha he hv hexp
  refine ⟨U,hU,h0,hsub,?_⟩
  intro I T N d rank s t hT hN hp hr hs ht
  choose A idx hidx hnorm hterm hval using fun γ => rows T N hT hN γ s⁻¹ (hp γ)
  choose term hscale hrow using fun l γ => SignedTransferRows.row (A γ) (t l) d rank hr
  refine ⟨fun l γ => ⟨_,term l γ⟩, ?_, ?_⟩
  · intro l γ B
    refine ⟨idx γ,hidx γ,?_,?_⟩
    · intro v hvU
      rw [hnorm γ _ hvU]
      exact existsUnique_congr fun k => orbit_iff (t l) _ _ v (hscale l γ k).1
    · intro k y v
      obtain ⟨hx, hy, hw, _⟩ := hterm γ k
      have heq : v = ((A γ).term k).x := (hscale l γ k).1
      rw [heq]
      refine ⟨hx,hy,?_⟩
      change (term l γ k).weight = _
      rw [(hscale l γ k).2,hw]
      simp only [y, div_eq_mul_inv, mul_inv_rev]
      ring
  · intro φ
    filter_upwards [GermDilation.small ht d φ (hU.mem_nhds h0)] with l hl
    intro γ
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [mul_assoc, hrow l γ, hval γ _ hl, mul_inv_cancel_left₀ hs]

end Langlands.Endoscopy.Generic
