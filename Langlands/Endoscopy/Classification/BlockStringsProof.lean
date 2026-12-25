import Langlands.Endoscopy.Classification.BlockStrings
import Langlands.Correspondence.AssemblyDeterminant
import Langlands.Representation.Classification.SegmentSpecialConstituentExistenceProof
import Langlands.Representation.Classification.SegmentCenteredSpecialSquareIntegrabilityProof
import Langlands.Representation.Classification.UnitarySupercuspidalInductionTempered
import Langlands.Representation.Classification.SpehExistenceProof

/-! # Construction of actual general linear blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local Parameter

universe u v w i f h o

/-- Boundedness on a group controls both positive and negative powers. -/
theorem norm_one_of_bounded_character {G : Type*} [Group G] (χ : G →* ℂˣ)
    (hb : ∃ M : ℝ, ∀ g, ‖(χ g : ℂ)‖ ≤ M) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  obtain ⟨M, hM⟩ := hb
  have h : ∀ a, ‖(χ a : ℂ)‖ ≤ 1 := by
    intro a
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M h
    apply hn.not_ge
    simpa only [map_pow, Units.val_pow_eq_pow_val, norm_pow] using hM (a ^ n)
  refine le_antisymm (h g) ?_
  have hp := norm_pos_iff.mpr (χ g).ne_zero
  apply (inv_le_one₀ hp).mp
  simpa only [map_inv, Units.val_inv_eq_inv_val, norm_inv] using h g⁻¹

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
namespace WeilRow
variable {n : ℕ} (R : WeilRow F n)

/-- Evaluate the determinant as a continuous polynomial on the compact closure. -/
theorem det_norm (w : localWeilGroup F) : ‖(irreducibleWeilDeterminant F R.weilClass w : ℂ)‖ = 1 := by
  apply norm_one_of_bounded_character
  have hc : Continuous (fun g : ComplexGL (R.d+1) => ‖g.val.det‖) :=
    Units.continuous_val.matrix_det.norm
  obtain ⟨M,hM⟩ := IsCompact.bddAbove_image R.bounded hc.continuousOn
  refine ⟨M, fun g => ?_⟩
  change ‖LinearMap.det (Matrix.toLin' (R.ρ g).val)‖ ≤ M
  rw [LinearMap.det_toLin']
  exact hM ⟨R.ρ g, subset_closure (Set.mem_range_self _), rfl⟩

variable {e : ReciprocityCandidate F} {c : SupercuspidalMap.{f,0,max f h} F}

/-- Transfer the norm through reciprocity and use square-integrability of the
supercuspidal representation with this central character. -/
theorem unitary_base (hc : SupercuspidalDeterminantCompatibility F e c) :
    letI := F.canonicalTopologicalData.topology
    ∀ A : Langlands.GeneralLinear.SupercuspidalRep.{f,max f h}
        (F := F.Carrier) (n := R.d + 1),
      A.isoClass = c R.d.succPNat R.weilClass → IsUnitarizable A.obj.representation := by
  let T := F.canonicalTopologicalData
  let := T.topology
  intro A ha
  obtain ⟨ω,hω⟩ := AssemblyDeterminant.exists_centralCharacter F c e hc R.weilClass
  have hact := AssemblyDeterminant.hasScalarCharacter_of_isoClass F c e hc R.weilClass ω hω A ha
  have hu (a : F.Carrierˣ) : ‖(ω a : ℂ)‖ = 1 := by
    obtain ⟨w,rfl⟩ := reciprocityHom_surjective F e a
    rw [hω]
    exact R.det_norm w
  have hi : A.obj.representation.IsIrreducible := A.property.1
  let : Nontrivial A.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (Langlands.GeneralLinear (R.d+1) F.Carrier)) A.obj.representation.asModule
  obtain ⟨ω'⟩ := (glSquareIntegrableCentralCharacter.{f,max f h}
    p F T _ (Nat.succ_pos R.d) A.obj A.obj.representation ω A.property.2.1 hact).2.1.mpr hu
  apply glSquareIntegrableUnitarity.{f,max f h} p F T _ (Nat.succ_pos R.d) _ _ hi
  exact isSquareIntegrable_of_essential_of_unitaryCentralCharacter T (Nat.succ_pos R.d)
    (RankinSelberg.supercuspidal_isEssentiallySquareIntegrable F R.d A.obj hi A.property.2) ω'

theorem exists_match (c : SupercuspidalMap.{f,0,max f h} F) (k : ℕ) (hk : 0 < k) :
    ∃ D : SpehDatum.{f,h} F F.canonicalTopologicalData, R.Matches c k D := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let Δ := segmentOf F c R.weilClass R.m
  obtain ⟨π,hπ,_⟩ := segmentSpecialConstituentExistence.{f,max f h} F T Δ
  exact ⟨⟨Δ.degree, Δ.degree_pos, k, hk,
    T.segmentFactor π (-(((Δ.length : ℝ) - 1) / 2))⟩, rfl, π, hπ, rfl, rfl⟩

theorem discrete (hc : SupercuspidalDeterminantCompatibility F e c) {k : ℕ}
    {D : SpehDatum.{f,h} F F.canonicalTopologicalData} (hm : R.Matches c k D) :
    D.rank = n ∧ D.IsDiscreteSeries := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let Δ := segmentOf F c R.weilClass R.m
  obtain ⟨-,π,hπ,he,hh⟩ := hm
  refine ⟨he.trans R.size, ?_⟩
  have hq := hπ.isSegmentQuotient
  obtain ⟨A,hA,_⟩ := hπ
  have hsq := segmentCenteredSpecialSquareIntegrability.{f,h} F T Δ A hA
    (R.unitary_base hc A hA) π hq
  have hi : π.representation.IsIrreducible := hq.choose_spec.2.1
  rcases D with ⟨r,hr,l,hl,δ⟩
  change r = Δ.degree at he
  subst r
  change δ = T.segmentFactor π (-(((Δ.length : ℝ) - 1) / 2)) at hh
  subst δ
  exact ⟨(isIrreducible_twist_iff _ _).mpr hi, hsq.2, hsq.1⟩

end WeilRow

/-- Pass to the admissible irreducible label without changing the
equivalence class of the chosen representation. -/
private theorem matrix_label (n m : ℕ) (he : n = m) :
    letI := F.canonicalTopologicalData.topology
    ∀ π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear m F.Carrier),
    π.IsIrreducible →
    ∃ (r : LocalGroup.Irr.{f,max f h} (matrixGroup F n))
      (e : (matrixGroup F n).X ≃ₜ* Langlands.GeneralLinear m F.Carrier),
      Nonempty (Representation.Equiv ((matrixGroup F n).model r).representation
        (π.representation.comp e.toMulEquiv.toMonoidHom)) := by
  subst n
  let T := F.canonicalTopologicalData
  let := T.topology
  intro π hi
  let r := SmoothRep.irreducibleIsoClass π hi
  obtain ⟨hr,heq⟩ := r.exists_eq.choose_spec
  have ha := (CuspidalSupport.cuspidalEmbedding F T m r.exists_eq.choose hr).1
  exact ⟨⟨r,ha⟩, ContinuousMulEquiv.refl _,
    (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hr hi).mp heq⟩

theorem blockStrings : BlockStringsStatement.{u,v,w,i,f,h,o} := by
  intro p _ F e c hc W _ _ K B R
  let A := F.canonicalTopologicalData
  let := A.topology
  constructor
  · have aux (b : B.C.Block) :
        ∃ (r : LocalGroup.Irr.{f,max f h} (matrixGroup F (B.C.dim b)))
          (D : SpehDatum.{f,h} F A)
          (π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear D.degree F.Carrier))
          (g : (matrixGroup F (B.C.dim b)).X ≃ₜ* Langlands.GeneralLinear D.degree F.Carrier),
          (R b).Matches c (B.C.arthurDim b) D ∧
          IsIrreducibleQuotient D.centeredInduced.representation π.representation ∧
          Nonempty (Representation.Equiv
            ((matrixGroup F (B.C.dim b)).model r).representation
            (π.representation.comp g.toMulEquiv.toMonoidHom)) := by
      obtain ⟨D,hm⟩ := (R b).exists_match c _ (B.C.arthurPos b)
      obtain ⟨hr,hd⟩ := (R b).discrete hc hm
      obtain ⟨π,hπ⟩ := spehExistenceUniqueness.{f,h} F A D hd
      have he : B.C.dim b = D.degree := by
        change B.C.lDim b * B.C.arthurDim b = D.length * D.rank
        rw [hm.1, hr, Nat.mul_comm]
      obtain ⟨r,g,hg⟩ := matrix_label (F := F) _ _ he π hπ.2.1.1
      exact ⟨r,D,π,g,hm,hπ.2.1,hg⟩
    exact ⟨⟨matrixGroup F, fun b => (aux b).choose⟩, rfl, fun b => (aux b).choose_spec⟩
  intro T hT x q l _
  obtain ⟨D,π,g,hm,hq,hg⟩ := hT (q.gl l)
  obtain ⟨hr,hi,_,hsq⟩ := (R (q.gl l)).discrete hc hm
  exact ⟨D,π,g,hr,hm.1,hi,hsq,hq,hg⟩

end Langlands.Endoscopy.Classification
