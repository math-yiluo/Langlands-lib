import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicSubrepresentationStatement
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicLevi
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof
import Langlands.Group.LeftQuotientInversion
import Langlands.Representation.Aubert.General.CuspidalQuotientEmbedding
import Langlands.Representation.Aubert.General.JacquetAdmissibility
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof
import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof
import Langlands.Representation.Induction.Equivalences

/-! # The subrepresentation theorem for an idempotent parabolic -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Aubert.General
open HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open IdempotentParabolic

/-- An irreducible admissible representation with nonzero Jacquet module embeds in normalized
induction of an external tensor of irreducible admissible corner representations.
This is Godement–Jacquet, Proposition 2.12 and (2.8). -/
theorem idempotentParabolicSubrepresentation : IdempotentParabolicSubrepresentationStatement := by
  intro p hp F TF
  let : TopologicalSpace F.Carrier := TF.topology
  let : ValuativeRel F.Carrier := TF.valuativeRel
  let : IsNonarchimedeanLocalField F.Carrier := TF.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  intro B _ _ _ _ hSimple
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : IsModuleTopology F.Carrier B := ⟨rfl⟩
  intro V _ _ π hπ hi e he _ _ hrel
  let : TopologicalSpace he.Corner := moduleTopology F.Carrier he.Corner
  let : IsModuleTopology F.Carrier he.Corner := ⟨rfl⟩
  let : TopologicalSpace he.one_sub.Corner := moduleTopology F.Carrier he.one_sub.Corner
  let : IsModuleTopology F.Carrier he.one_sub.Corner := ⟨rfl⟩
  let : IsSimpleRing B := hSimple
  let : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F.Carrier B
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F.Carrier
  let : NonarchimedeanGroup Bˣ := nonarchimedeanGroup_units F.Carrier
  let P := parabolicUnits F.Carrier he
  let U := upperCornerUnits F.Carrier he
  let d := semidirectDecomposition F.Carrier he
  have hU : IsClosed (U : Set Bˣ) := isClosed_upperCornerUnits F.Carrier he
  have hδ := upperCorner_isUnimodularModulus F.Carrier he hU
  obtain ⟨K, hK, hcover⟩ := HarmonicAnalysis.idempotentParabolicIwasawa F.Carrier B e he
  let : CompactSpace (Induction.LeftQuotient P) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives P hK hcover
  let A : SmoothRep.{0, 0, 0} ℂ Bˣ := SmoothRep.of π hπ.1
  let J := (jacquetFunctor d hU).obj A
  let : Nontrivial J := by
    change Nontrivial (Jacquet.Localization.Coinvariants π U 1)
    exact Submodule.Quotient.nontrivial_iff.mpr hrel
  have hJ : J.IsAdmissible :=
    isAdmissible_jacquetFunctor_obj_of_iwahoriContraction d hU _
      (hasIwahoriContractionBasis F.Carrier he) A hπ
  let E := leviCornerEquiv F.Carrier he
  obtain ⟨τ, hτ, q, hq, f, hf⟩ :=
    CuspidalEmbedding.exists_irreducible_quotient_embedding d hU hδ E A hi
  let : IsTopologicalGroup (he.Corner)ˣ := isTopologicalGroup_units F.Carrier
  let : IsTopologicalGroup (he.one_sub.Corner)ˣ := isTopologicalGroup_units F.Carrier
  let : T2Space (he.Corner)ˣ := t2Space_units F.Carrier
  let : T2Space (he.one_sub.Corner)ˣ := t2Space_units F.Carrier
  let : LocallyCompactSpace (he.Corner)ˣ := locallyCompactSpace_units F.Carrier
  let : LocallyCompactSpace (he.one_sub.Corner)ˣ := locallyCompactSpace_units F.Carrier
  let : TotallyDisconnectedSpace (he.Corner)ˣ := totallyDisconnectedSpace_units F.Carrier
  let : TotallyDisconnectedSpace (he.one_sub.Corner)ˣ := totallyDisconnectedSpace_units F.Carrier
  have hJ' : ((SmoothRep.pullbackFunctor E.symm).obj J).IsAdmissible :=
    isAdmissible_comp_continuousMulEquiv J.representation E.symm hJ
  have hτ' : τ.IsAdmissible := by
    refine Langlands.Unramified.SphericalExistence.isAdmissible_of_surjective ?_
      (SmoothRep.hom q) hq hJ'
    intro H
    exact ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      ((he.Corner)ˣ × (he.one_sub.Corner)ˣ)).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 H H.mem_nhds_one
  obtain ⟨V₁, V₂, σ₁, σ₂, h₁, i₁, h₂, i₂, ⟨s⟩⟩ :=
    admissibleProductFactorization _ _ τ τ.representation hτ' hτ
  let coeff : (inducingRepresentation d hU ((SmoothRep.pullbackFunctor E).obj τ)).Equiv
      (idempotentInducingRepresentation F.Carrier he σ₁ σ₂) :=
    twistEquiv (parabolicHalfModulus F.Carrier he) (Representation.Equiv.mk s.toLinearEquiv (by
      intro g
      change s.toLinearEquiv.toLinearMap.comp (τ.representation (E (d.projection g))) =
        (Representation.tprod (σ₁.comp (MonoidHom.fst _ _)) (σ₂.comp (MonoidHom.snd _ _))
          (parabolicCornerHom F.Carrier he g)).comp s.toLinearEquiv.toLinearMap
      rw [parabolicCornerHom_eq F.Carrier he d g]
      exact s.isIntertwining' (E (d.projection g))))
  let induced := Induction.smoothInducedEquiv P coeff
  refine ⟨V₁, inferInstance, inferInstance, σ₁, V₂, inferInstance, inferInstance, σ₂,
    h₁, i₁, h₂, i₂, induced.toIntertwiningMap.comp (SmoothRep.hom f), ?_⟩
  exact induced.toLinearEquiv.injective.comp hf

end Langlands.GodementJacquet.SimpleAlgebra
