import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadStatement
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderStatement
import Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentWeylRigidity
import Langlands.Covering.KazhdanPatterson.KPUniformTensorReversal
import Langlands.Covering.KazhdanPatterson.KPLeviSelfJacquetMultiplicity
import Langlands.Covering.KazhdanPatterson.KPShapeReversedEndpoints
import Langlands.Covering.KazhdanPatterson.KPReversedInductionQuotient
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.CoverOppositeJacquetReversal
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderProof

/-! # The socle and cosocle of the normalized inductions of a segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory SmoothRep
open GeneralLinear (BlockShape)
open Aubert.General
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

section ShapeTransport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
  {I : Finset (Fin (r - 1))} {B : BlockShape r}

private def kpShapeConjugationIso (g : σ.Extension) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (e : kpStandardLevi σ I ≃ₜ* leviPreimage B σ),
    (∀ x : kpStandardLevi σ I, (e x).val = x.val) →
    ∀ (hRoot : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
      (hShape : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ),
    ∀ A : SmoothRep.{0, u, u} ℂ (leviPreimage B σ),
      pullback e ((conjugationFunctor g hShape).obj A) ≅
      (conjugationFunctor g hRoot).obj (pullback e A) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro e he hRoot hShape A
  apply SmoothRep.mkIso
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun x => ?_
  apply LinearMap.ext
  intro v
  change A.representation (conjugationEquiv g hShape (e x)) v =
    A.representation (e (conjugationEquiv g hRoot x)) v
  have hx : conjugationEquiv g hShape (e x) = e (conjugationEquiv g hRoot x) := by
    apply Subtype.ext
    simp only [conjugationEquiv_apply, he]
  rw [hx]

end ShapeTransport

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The segment constituent formulas follow from the covered cuspidal geometric
lemma, factor matching for associated covered data, cuspidality of the inducing
tensors, and conjugation of the split opposite radical. -/
theorem kpSegmentSocleHead_of_coveredInputs
    (hGeo : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hJH : KPLeviCuspidalJordanHolderStatement.{u})
    (hTensor : KPMetaplecticTensorProductStatement.{u})
    (hTensorCusp : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (r n : ℕ)
      (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
      (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
      (B : BlockShape r)
      (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
      (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hB : 0 < B.length)
      (π : ∀ i : Fin B.length,
        letI := (Dᵢ i).topology
        GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)
      (ω : Subgroup.center σ.Extension →* ℂˣ)
      (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
      IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω A →
      (∀ i : Fin B.length,
        letI := (Dᵢ i).topology
        IsKPQuasicuspidal (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (π i).obj.representation) →
      letI := D.topology
      IsKPLeviQuasicuspidal σ D hn B A.obj.representation)
    (hShape : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (r n : ℕ)
      (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
      (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (I : Finset (Fin (r - 1))) (B : BlockShape r), kpRootShape r I = B →
      letI := D.topology
      ∃ (e : kpStandardLevi σ Finset.univ ≃ₜ* σ.Extension)
        (eB : kpStandardLevi σ I ≃ₜ* leviPreimage B σ),
        (∀ x : kpStandardLevi σ Finset.univ, e x = x.val) ∧
        (∀ x : kpStandardLevi σ I, (eB x).val = x.val) ∧
        (∀ A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B, Nonempty (
          pullback e ((kpNormalizedInduction σ D hn ε B).obj A).obj ≅
            (kpLeviInduction σ D hn (Finset.subset_univ I)).obj (pullback eB A.obj))) ∧
        (∀ Y : KPGenuineSmoothRep.{u, u} σ D.topology ε, Nonempty (
          pullback eB ((kpNormalizedJacquet σ D hn ε B).obj Y).obj ≅
            (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj (pullback e Y.obj))) ∧
        ∀ A : SmoothRep.{0, u, u} ℂ (leviPreimage B σ),
          IsKPLeviQuasicuspidal σ D hn B A.representation →
          IsKPStandardCuspidal σ D hn I (pullback eB A))
    (hOpp : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (r n : ℕ)
      (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
      (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
      (B : BlockShape r) (g : σ.Extension), projection σ g = B.reverseMatrix F →
      letI := D.topology
      ∀ x : σ.Extension, x ∈ (kpOppositeParabolicTriple σ D hn B).U ↔
        g⁻¹ * x * g ∈ (kpParabolicTriple σ D hn B.reverse).U) :
    KPSegmentSocleHeadStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε Δ hBase hQBase hExp m ω τ τ' hτ hτ'
  let B := Δ.shape
  let σ := G Δ.degree
  let Ds := D Δ.degree
  let : TopologicalSpace σ.Extension := Ds.topology
  let : IsTopologicalGroup σ.Extension := Ds.isTopologicalGroup
  let I := BlockShape.leviRootSubsetEquiv Δ.degree B
  let Ktop : Finset (Fin (Δ.degree - 1)) := Finset.univ
  let hIK : I ⊆ Ktop := Finset.subset_univ _
  have hB : kpRootShape Δ.degree I = B := kpRootShape_leviRootSubsetEquiv _ B
  obtain ⟨e, eB, heWhole, heB, heInd, heJacquet, hCusp⟩ := hShape F Δ.degree n σ Ds hn ε I B hB
  let T := pullback eB τ.obj
  let T' := pullback eB τ'.obj
  let κ := fun i : Fin B.length => K (B.size i)
  let Dᵢ := fun i : Fin B.length => D (B.size i)
  let Members := ∀ i : Fin B.length,
    KPGenuineSmoothRep.{u, u} (G (B.size i)) (Dᵢ i).topology ε
  let Tensor (π : Members) (A : KPGenuineLeviSmoothRep.{u, u} σ Ds.topology ε B) : Prop :=
    IsGenuineMetaplecticTensorProduct B n σ hn Ds ε κ H c m hA Dᵢ Δ.length_pos π ω A
  let g : σ.Extension := ⟨1, B.reverseMatrix F⟩
  have hg : projection σ g = B.reverseMatrix F := rfl
  have hgr : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ :=
    uniform_reverseLift_leviMembership Δ.rank_pos σ hg
  have hmem (x : σ.Extension) : x ∈ kpStandardLevi σ I ↔ x ∈ leviPreimage B σ := by
    change projection σ x ∈ (kpRootShape Δ.degree I).leviSubgroup F ↔
      projection σ x ∈ B.leviSubgroup F
    rw [hB]
  have hgI (x : σ.Extension) :
      x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I :=
    (hmem x).trans ((hgr x).trans (hmem _).symm)
  have hFacIrr (word : Fin B.length → ℕ) (i : Fin B.length) :
      letI := (D Δ.rank).topology
      (Δ.member (word i)).obj.IsIrreducible :=
    Δ.member_isIrreducible (word i) hBase
  have hFacQC (word : Fin B.length → ℕ) (i : Fin B.length) :
      letI := (D Δ.rank).topology
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn (Δ.member (word i)).obj.representation :=
    KPSegment.member_quasicuspidal hn Δ hQBase (word i)
  have hσ : steinbergKPCocycle (hc Δ.degree) (ψ Δ.degree) n hn hA H c = σ :=
    steinbergKPCocycle_eq_twist_zero (hc Δ.degree) (ψ Δ.degree) hn hA H c
  have huniq (word : Fin B.length → ℕ) :
      ∀ A A' : KPGenuineLeviSmoothRep.{u, u} σ Ds.topology ε B,
        Tensor (fun i => Δ.member (word i)) A →
        Tensor (fun i => Δ.member (word i)) A' → Nonempty (A ≅ A') := by
    let Unique (γ : CentralTwoCocycle (GeneralLinear Δ.degree F) (rootsOfUnity n F)) : Prop :=
      ∀ (mγ : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) γ
          (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (Dγ : LocalSplitData (projection γ)) (ωγ : Subgroup.center γ.Extension →* ℂˣ),
        letI := Dγ.topology
        ∀ A A' : KPGenuineLeviSmoothRep.{u, u} γ Dγ.topology ε B,
          IsGenuineMetaplecticTensorProduct B n γ hn Dγ ε κ H c mγ hA Dᵢ Δ.length_pos
            (fun i => Δ.member (word i)) ωγ A →
          IsGenuineMetaplecticTensorProduct B n γ hn Dγ ε κ H c mγ hA Dᵢ Δ.length_pos
            (fun i => Δ.member (word i)) ωγ A' → Nonempty (A ≅ A')
    have hu : Unique (steinbergKPCocycle (hc Δ.degree) (ψ Δ.degree) n hn hA H c) := by
      intro mγ Dγ ωγ
      exact (hTensor F n hζ hn hA H hH c B Δ.length_pos
        (hc Δ.degree) (ψ Δ.degree) (fun i => hc (B.size i)) (fun i => ψ (B.size i))
        (hψ Δ.degree) (fun i => hψ (B.size i)) mγ Dγ Dᵢ ε
        (fun i => Δ.member (word i)) (hFacIrr word) ωγ).2
    exact (congrArg Unique hσ).mp hu m Ds ω
  let rev (A : KPGenuineLeviSmoothRep.{u, u} σ Ds.topology ε B) :=
    uniformReverseTensorTransport Δ.rank_pos σ Ds ε hg A
  let wordUp : Fin B.length → ℕ := fun i => i.val
  let wordDown : Fin B.length → ℕ := fun i => i.rev.val
  have hwUp : Function.Injective wordUp := Fin.val_injective
  have hwDown : Function.Injective wordDown := Fin.val_injective.comp Fin.rev_injective
  have hDown : (Δ.factorsDown : Members) = fun i => Δ.member (wordDown i) :=
    funext fun i => (Δ.factorsDown_eq_rev i).trans (Δ.factors_apply i.rev)
  have hUp : (fun i : Fin B.length => Δ.factorsDown i.rev) = (Δ.factors : Members) := by
    funext i
    exact (Δ.factorsDown_eq_rev i.rev).trans
      (congrArg (fun j : Fin B.length => Δ.member j.val) (Fin.rev_rev i))
  have hτd : Tensor (fun i => Δ.member (wordDown i)) τ' :=
    (congrArg (fun π : Members => Tensor π τ') hDown).mp hτ'
  have hτrd : Tensor (fun i => Δ.member (wordDown i)) (rev τ) :=
    isGenuineMetaplecticTensorProduct_uniformReverse Δ.rank_pos σ Ds ε hg n hn hA
      Δ.length_pos (K Δ.rank) H c (D Δ.rank) m Δ.factors ω τ hτ
  have hτ'r : Tensor (fun i => Δ.factorsDown i.rev) (rev τ') :=
    isGenuineMetaplecticTensorProduct_uniformReverse Δ.rank_pos σ Ds ε hg n hn hA
      Δ.length_pos (K Δ.rank) H c (D Δ.rank) m Δ.factorsDown ω τ' hτ'
  have hτ'rev : Tensor Δ.factors (rev τ') :=
    (congrArg (fun π : Members => Tensor π (rev τ')) hUp).mp hτ'r
  obtain ⟨eτ⟩ := huniq wordUp τ (rev τ') hτ hτ'rev
  obtain ⟨eτ'⟩ := huniq wordDown τ' (rev τ) hτd hτrd
  let forget : KPGenuineLeviSmoothRep.{u, u} σ Ds.topology ε B ⥤
      SmoothRep.{0, u, u} ℂ (leviPreimage B σ) :=
    (genuineSmoothProperty (leviPreimageCoefficientInclusion B σ) ε).ι
  let eτs : τ.obj ≅ (conjugationFunctor g hgr).obj τ'.obj := forget.mapIso eτ
  let eτ's : τ'.obj ≅ (conjugationFunctor g hgr).obj τ.obj := forget.mapIso eτ'
  have hQ (word : Fin B.length → ℕ) (A : KPGenuineLeviSmoothRep.{u, u} σ Ds.topology ε B)
      (hX : Tensor (fun i => Δ.member (word i)) A) :
      IsKPStandardCuspidal σ Ds hn I (pullback eB A.obj) :=
    hCusp A.obj
      (hTensorCusp F Δ.degree n σ Ds hn B κ H c m Dᵢ ε hA Δ.length_pos
        (fun i => Δ.member (word i)) ω A hX (hFacQC word))
  have hImm (word : Fin B.length → ℕ) (hword : Function.Injective word)
      (A : KPGenuineLeviSmoothRep.{u, u} σ Ds.topology ε B)
      (hX : Tensor (fun i => Δ.member (word i)) A) :
      HasJordanHolderMultiplicity
        ((kpLeviJacquet.{u, u} σ Ds hn hIK).obj
          ((kpLeviInduction.{u, u} σ Ds hn hIK).obj (pullback eB A.obj))).obj
        (pullback eB A.obj).obj 1 := by
    have hi : (pullback eB A.obj).IsIrreducible :=
      (CuspidalSupport.isIrreducible_comp_iff A.obj.representation eB.toMonoidHom eB.surjective).mpr hX.1
    refine kpLeviJacquetInduction_multiplicity_one hGeo σ Ds hn hIK _ hi (hQ word A hX)
      (fun y hw hroot e => ?_)
    obtain ⟨w, hw⟩ := hw
    let hshape (x : σ.Extension) : x ∈ leviPreimage B σ ↔ y⁻¹ * x * y ∈ leviPreimage B σ :=
      (hmem x).symm.trans ((hroot x).trans (hmem _))
    obtain ⟨e⟩ := e
    let C := (conjugationFunctor y hshape).obj A.obj
    let ef : pullback eB A.obj ≅ pullback eB C :=
      e ≪≫ (kpShapeConjugationIso σ Ds y eB heB hroot hshape A.obj).symm
    let q := pullbackFunctor.{u, u, u} eB.symm
    let ef' : A.obj ≅ C :=
      (pullbackSymmIso eB A.obj).symm ≪≫ q.mapIso ef ≪≫ pullbackSymmIso eB C
    exact (hmem y).mpr (Δ.weylRigidity_of_injective_word n hn hA hExp.1 hBase m word hword ω
      A hX y w hw hshape ⟨ef'⟩)
  have hT : T.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_iff τ.obj.representation eB.toMonoidHom eB.surjective).mpr hτ.1
  have hgtop : g ∈ kpStandardLevi σ Ktop := by
    obtain ⟨x, hx⟩ := e.surjective g
    have hgx : x.val = g := (heWhole x).symm.trans hx
    exact hgx ▸ x.property
  have hWeyl : KPWeylAssociate σ I I g := ⟨B.reversePermutation, hg⟩
  have hSame := hJH F Δ.degree n σ Ds hn Ktop I I hIK hIK T T' hT (hQ wordUp τ hτ)
    g hgtop hWeyl hgI ⟨(pullbackFunctor.{u, u, u} eB).mapIso eτ's ≪≫
      kpShapeConjugationIso σ Ds g eB heB hgI hgr τ.obj⟩
  have hCU := hOpp F Δ.degree n σ Ds hn B g hg
  exact kpShapeInductions_commonEndpoints σ Ds hn ε e eB
    (fun A => (heInd A).some) (fun Y => (heJacquet Y).some) τ τ' hτ.1 hτ'.1 hSame
    (hImm wordUp hwUp τ hτ) (hImm wordDown hwDown τ' hτd)
    (kpNormalizedJacquet_detects_reversedInduction_image σ Ds hn ε B g hg hgr hCU
      τ τ' hτ.1 ⟨eτs⟩)
    (kpNormalizedJacquet_detects_reversedInduction_image σ Ds hn ε B g hg hgr hCU
      τ' τ hτ'.1 ⟨eτ's⟩)

/-- The segment constituent formulas follow from factor matching for associated
covered cuspidal data. The covered cuspidal geometric lemma, uniqueness of
metaplectic tensors, cuspidality of the inducing tensors, the comparison of
root-indexed and shape-indexed parabolic functors, and conjugation of the split
opposite radical are supplied by their Library proofs. -/
theorem kpSegmentSocleHead_of_jordanHolder
    (hJH : KPLeviCuspidalJordanHolderStatement.{u}) :
    KPSegmentSocleHeadStatement.{u} := by
  refine kpSegmentSocleHead_of_coveredInputs kpLeviCuspidalGeometricLemma hJH
    kpMetaplecticTensorProduct ?_ ?_ ?_
  · intro F _ _ _ _ r n σ D hn B κ H c m Dᵢ ε hA hB π ω τ hτ hQC
    exact kpMetaplecticTensor_quasicuspidal hn B σ D κ H c m Dᵢ ε hA hB π ω τ hτ hQC
  · intro F _ _ _ _ r n σ D hn ε I B hB
    let : TopologicalSpace σ.Extension := D.topology
    refine ⟨kpWholeLeviEquiv σ D, kpShapeLeviEquiv σ D I hB, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rfl
    · intro x
      subst B
      rfl
    · intro A
      exact ⟨kpNormalizedInductionShapeIso σ D hn ε I hB A⟩
    · intro Y
      exact ⟨kpNormalizedJacquetShapeIso σ D hn ε I hB Y⟩
    · exact isKPStandardCuspidal_of_shape σ D hn I hB
  · intro F _ _ _ _ r n σ D hn B g hg x
    exact kpReverse_conj_mem_oppositeRadical_iff σ B g hg D hn x

/-- Kaplan–Lapid–Zou, Proposition 7.2, socle and cosocle part: for a segment
whose base is irreducible and quasicuspidal and whose exponent is the
reducibility exponent, the normalized inductions of the metaplectic tensors in
ascending and descending order have interchanged irreducible socles and
cosocles, and both constituents occur with multiplicity one in the ascending
induction. -/
theorem kpSegmentSocleHead : KPSegmentSocleHeadStatement.{u} :=
  kpSegmentSocleHead_of_jordanHolder kpLeviCuspidalJordanHolder

end Langlands.KazhdanPatterson
