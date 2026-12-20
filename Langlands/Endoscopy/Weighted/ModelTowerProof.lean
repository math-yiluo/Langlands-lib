import Langlands.Endoscopy.Weighted.ModelTower
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.TorusLieMeasureProof
import Langlands.BruhatTits.MaximalProP.AvailableChamberMaximality
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Stabilizers and normalized measures in an integral-model recursion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe u i j k s t r

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]

namespace ModelNode

variable (N : ModelNode.{u,i,j,k} T)

/-- The model Haar measure is regular and right invariant, and the given embeddings
uniquely specify the topological group identifications with the stabilizers. -/
theorem realized : N.Realized := by
  let : TopologicalSpace (rationalPoints N.G) := rationalPointTopology F N.G.X
  let : IsTopologicalGroup (rationalPoints N.G) := rationalPoint_isTopologicalGroup F N.G
  let : LocallyCompactSpace (rationalPoints N.G) := rationalPoint_locallyCompactSpace F N.G
  let : SecondCountableTopology (rationalPoints N.G) := rationalPoint_secondCountableTopology F N.G
  let : T2Space (rationalPoints N.G) := rationalPoint_t2Space F N.G
  let : MeasurableSpace (rationalPoints N.G) := borel _
  let : BorelSpace (rationalPoints N.G) := ⟨rfl⟩
  refine ⟨rationalPoint_t2Space F N.G, ?_, ?_, ?_⟩
  · exact Measure.regular_haarMeasure (K₀ := compactUnit N.model)
  · exact ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
      (BruhatTits.MaximalProP.rationalPoints_modularCharacter_eq_one N.reductive)
      (groupHaar N.model)
  · choose f hf using fun c => (stabilizerStatement N.G (N.point c)).2
      (N.embedding c) (N.subgroup c) (N.represents c)
    refine ⟨f, hf, ?_⟩
    intro g hg
    funext c
    let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
    exact ContinuousMulEquiv.ext fun z => Subtype.ext ((hg c z).trans (hf c z).symm)

variable {X : Type r} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
  (hT : IsTorus T.toGrp)

/-- Transport from the reduction measure is equivalent to the volume test on the
images of the positive subgroup under the centralizer embeddings. -/
theorem induced_iff_normalized (p : N.Realized) (dt : pointMeasure T) (hd : ReductionHaar e hT dt)
    (m : N.data.Measures) :
    LieSumData.InducedByTorus p.2.2.2.choose dt m ↔ N.Normalized e hT m := by
  let := p.1
  let := p.2.1
  let := p.2.2.1
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let f := p.2.2.2.choose
  have hf : ∀ c z, (f c z).val = rationalPoints.map (N.embedding c) z := p.2.2.2.choose_spec.1
  refine ((torusLieMeasure N.data e hT f).2.1 dt hd m).trans ?_
  apply forall_congr'
  intro c
  suffices he : (f c).symm ⁻¹' (torusPositive T hT : Set (rationalPoints T.toGrp)) =
      {g | g.val ∈ rationalPoints.map (N.embedding c) ''
        (torusPositive T hT : Set (rationalPoints T.toGrp))} by
    rw [he]
    exact Iff.rfl
  ext g
  constructor
  · intro hg
    exact ⟨(f c).symm g, hg, (hf c _).symm.trans (congrArg Subtype.val
      ((f c).apply_symm_apply g))⟩
  · rintro ⟨z, hz, r⟩
    have eq : f c z = g := Subtype.ext ((hf c z).trans r)
    rw [Set.mem_preimage, ← eq, (f c).symm_apply_apply]
    exact hz

/-- The volume tests determine the stabilizer measures and the compatible quotient
measures together. -/
theorem unique_normalized (p : N.Realized) (dt : pointMeasure T) (hd : ReductionHaar e hT dt) :
    ∃! m : N.data.Measures, N.Normalized e hT m := by
  let := p.1
  let := p.2.1
  let := p.2.2.1
  exact (existsUnique_congr (N.induced_iff_normalized e hT p dt hd)).mp
    ((torusLieMeasure N.data e hT p.2.2.2.choose).1 dt hd.1)

end ModelNode

/-- Realize every model node and characterize reduction evaluation by the unique
family of measures satisfying all the stabilizer volume tests. -/
theorem modelTowerStatement {X : Type r} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) {α : Type s} (H : StableTower.{s,t} α)
    (N : α → ModelNode.{u,i,j,k} T) : ModelTowerStatement e hT H N := by
  refine ⟨fun x => (N x).realized, ?_, ?_⟩
  · obtain ⟨dt, hd, _⟩ := (reductionHaar e hT).2.1
    have h x := (N x).unique_normalized e hT (N x).realized dt hd
    exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec.1,
      fun n hn => funext fun x => (h x).choose_spec.2 (n x) (hn x)⟩
  · intro p dt hd z
    apply exists_congr
    intro m
    exact and_congr_left' (forall_congr' fun x =>
      (N x).induced_iff_normalized e hT (p x) dt hd (m x))

end Langlands.Endoscopy.Weighted.RationalLie
