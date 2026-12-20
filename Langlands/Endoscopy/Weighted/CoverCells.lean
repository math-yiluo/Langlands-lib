import Langlands.Endoscopy.Weighted.CellHeights
import Langlands.Endoscopy.Weighted.CentralizerPositivityProof
import Langlands.Endoscopy.Weighted.CentralizerHeightProof
import Langlands.Endoscopy.Weighted.LeviFaceHeight
import Langlands.Endoscopy.Weighted.LeviCoverHeightProof
import Langlands.Endoscopy.Weighted.FaceLeviProof
import Langlands.Endoscopy.Weighted.FaceCoverProof

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace CentralizerArrangement

section Units

variable {J K : GroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
  [IsAffine K.X.left] (N : LocalFieldIntegralModel F J)

/-- The untwisted unit of an integral model. -/
def unitOfModel : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints J))) where
  K := N.integralPoints
  isOpen := N.isOpen_integralPoints_localField
  isCompact := N.isCompact_integralPoints_localField
  origin := 1
  normalizes := by simp [TwistedSpace.ofAut]

/-- Its restriction along a closed subgroup inclusion. -/
def unitOn (f : K ⟶ J) (hf : IsClosedSubgroup f) :
    TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints K))) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion f.hom.hom.left := hf
  have he : _root_.Topology.IsClosedEmbedding (rationalPoints.map f) :=
    isClosedEmbedding_rationalPointMap F f.hom.hom
  exact {
    K := N.integralPoints.comap (rationalPoints.map f)
    isOpen := N.isOpen_integralPoints_localField.preimage he.continuous
    isCompact := he.isCompact_preimage N.isCompact_integralPoints_localField
    origin := 1
    normalizes := by simp [TwistedSpace.ofAut] }

end Units

variable  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  (A : CentralizerArrangement.{u,v,w,w'} L)

abbrev faceIndices := ↥(leviSpaces A.R (A.Rr.subtorusSpace A.V.f))

abbrev chosenFace (ξ : A.E) (s : A.faceIndices) :=
  descentSection A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R') ξ s.val

/-- Index all Levi spaces, including the ones with vanishing coefficient. -/
def faceScalar (s : A.faceIndices) : ℂ :=
  dDescent (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R') (A.Rr.subtorusSpace A.V.f) s.val

omit [IsAffineHom M.X.hom] in
theorem chosenFace_mem (ξ : A.E) (s : A.faceIndices) :
    A.chosenFace ξ s ∈ faces A.R (A.Rr.subtorusSpace A.V.f) := by
  have hle : s.val ≤ A.Rr.subtorusSpace A.V.f := by
    obtain ⟨Q, -, hQ⟩ := Finset.mem_image.mp s.property
    rw [← hQ]
    exact faceSpace_le Q
  rw [mem_faces_iff]
  unfold chosenFace descentSection
  split
  · next h => exact ⟨_, hle h.choose_spec.1.1, rfl⟩
  · exact ⟨0, Submodule.zero_mem _, by ext; simp [posSet]⟩

/-- The common height data and integral cells for the faces selected by a
transverse offset in a centralizer arrangement. -/
structure CoverCells (D : Cv.TorusModel) where
  ξ : A.E
  transverse : IsTransverseOffset A.R (A.Rr'.subtorusSpace A.V'.f) (A.Rr.subtorusSpace A.V.f) ξ
  CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
    (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) (unitOfModel C.model) L.R A.R
    (A.Rr.subtorusSpace A.V.f)
  actual : CH.IsActual L A.Rr' A.V' A.Rr A.V
  levi : ∀ s : A.faceIndices, FaceLevi A.Rr A.V (A.chosenFace ξ s)
  cover : ∀ s, FaceCover Cv (levi s)
  cell : ∀ s, D.Cell (cover s)

/-- Make the choices simultaneously from actual heights and actual preimages. -/
theorem exists_coverCells (D : Cv.TorusModel) : Nonempty (A.CoverCells D) := by
  obtain ⟨ξ, hξ⟩ := A.exists_transverseOffset WeightProjection.weightProjection
  obtain ⟨CH, ha⟩ := centralizerHeight T P C L (unitOfModel C.model) rfl rfl A.Rr' A.V'
    A.Rr A.V A.g A.compat A.vector_eq A.orthogonal
  let levi := fun s => Classical.choice (faceLevi T P C L A (A.chosenFace_mem ξ s))
  let cover := fun s => Classical.choice (faceCover T P C L A (levi s) Cv)
  exact ⟨⟨ξ, hξ, CH, ha, levi, cover, fun s => Classical.choice (D.exists_cell (cover s))⟩⟩

namespace CoverCells

variable {A} {D : Cv.TorusModel} (Z : A.CoverCells D)

omit [IsAffineHom M.X.hom] in
theorem closed (s : A.faceIndices) : IsClosedSubgroup (Z.cover s).incl := by
  have he : (Z.cover s).incl = (Z.cell s).e.inv ≫ D.S.cellLeviHom (Z.cell s).χ := by
    rw [← (Z.cell s).incl, Iso.inv_hom_id_assoc]
  rw [he]
  have : IsClosedImmersion (D.S.cellLeviHom (Z.cell s).χ).hom.hom.left :=
    D.S.cellLeviHom_closed _
  have : IsIso (Z.cell s).e.inv.hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (Z.cell s).e.inv
  unfold IsClosedSubgroup
  simp only [Grp.comp_hom_hom, Over.comp_left]
  infer_instance

def UL (s : A.faceIndices) := unitOn C.model (Z.levi s).incl
  (Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ (Z.levi s).represents)

def Us (s : A.faceIndices) := unitOn Cv.model (Z.cover s).incl (Z.closed s)

/-- Twisted weight restricted to the connected centralizer. -/
def weight (x : rationalPoints P.D) :=
  twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (Z.CH.twisted.height (rationalPoints.map P.incl x))

/-- Compatible face heights and their evaluation at any simultaneous
system of Levi, unipotent and compact factors. -/
structure Heights where
  FL : ∀ s, LeviFaceHeightData Z.CH.centralizer (A.chosenFace Z.ξ s)
    (TwistedSpace.ofAut (MulEquiv.refl _)) (Z.UL s)
  face : ∀ s, (FL s).IsActual (Z.levi s)
  CS : ∀ s, LeviCoverHeights (Z.cover s) (FL s).levi (Z.Us s)
  formula : ∀ x : rationalPoints P.D,
    ∀ (l : ∀ s, rationalPoints (Z.cover s).group) (t a : A.faceIndices → rationalPoints P.D),
    (∀ s, t s ∈ (FL s).N ∧ a s ∈ C.model.integralPoints ∧
      x = (FL s).j (rationalPoints.map (Z.cover s).π (l s)) * t s * a s) →
    Z.weight x = ∑ s, A.faceScalar s * twistedWeight (CS s).Rs (CS s).as
      ((CS s).data.sc.height (l s))

set_option maxHeartbeats 800000 in
theorem exists_heights : Nonempty Z.Heights := by
  obtain ⟨FL, hFL, CS, hw⟩ := A.twistedWeight_eq_sum_coverWeight centralizerPositivityStatement
    leviFaceHeight leviCoverHeight leviCoverWeight Z.transverse (unitOfModel C.model) rfl rfl
    Z.CH Z.actual (fun s hs => Z.levi ⟨s,hs⟩) (fun s hs => Z.UL ⟨s,hs⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) Cv (fun s hs => Z.cover ⟨s,hs⟩)
    (fun s hs => Z.Us ⟨s,hs⟩) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨⟨(fun s => FL s.val s.property), (fun s => hFL s.val s.property),
    (fun s => CS s.val s.property), ?_⟩⟩
  intro x l t a h
  have hj : Z.CH.j = rationalPoints.map P.incl := Z.actual.2.2.2.2.2.2.2.2.2.2.2.1
  unfold weight
  rw [← hj]
  exact hw x (fun s hs => l ⟨s,hs⟩) (fun s hs => t ⟨s,hs⟩) (fun s hs => a ⟨s,hs⟩)
    (fun s hs => h ⟨s,hs⟩)

namespace Heights

variable {Z} (W : Z.Heights)
  (Y : ∀ s, CellPoints.{u,k} D.S (Z.cell s).χ)
  (h : ∀ s, (Z.cell s).InLevi (Y s))

/-- Rows for the actual heights of the covering Levis. -/
def row (s : A.faceIndices) := (Z.cell s).heightRow (Y s) (W.CS s) rfl (h s)

variable (mL : ∀ s, (W.row Y h s).row.Measures) (δ : ∀ s, (Y s).C → ℂ)

/-- Assemble with the geometric descent coefficient of the Levi space. -/
def family (mL : ∀ s, (W.row Y h s).row.Measures) (δ : ∀ s, (Y s).C → ℂ) :
    CellFamily.{u,w',w',k,w'} D.S A.faceIndices where
  χ s := (Z.cell s).χ
  B := W.row Y h
  m := mL
  factor := δ
  scalar := A.faceScalar

variable [CharZero F] [ContinuousSMul (rationalPoints Cv.cover) (Space Cv.cover)]
  (hf : CellFaceStatement.{u,w',w',k}) (c : ∀ s, (Y s).C) (z : Space Cv.cover)
  (ν : Measure (LeftQuotient (stabilizer (rationalPoints Cv.cover) z)))
  [IsLocallyFiniteMeasure ν] (hc : IsClosed (orbit (rationalPoints Cv.cover) z))
  (hz : ∀ s, (W.row Y h s).image (c s) = z)
  (hcpr : ∀ s, (W.row Y h s).Comparison (c s) (mL s) (measureAt (hz s) ν))

include hf hc hz hcpr in
set_option maxHeartbeats 1200000 in
/-- The faces entering the Lie integral, with equality to the original
twisted weight on every representative of the covering quotient. -/
theorem faces :
    ∃ S : LieDescentRow.Faces (W.family Y h mL δ).W c z ν (lattice D.S),
      ∀ g, S.weight (Quotient.mk _ g) = Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) g) := by
  refine (W.family Y h mL δ).coverFaces hf c z ν hc hz hcpr
    (rationalPoints.map (Cv.πD ≫ Cv.d))
    (P := fun s => rationalPoints (Z.cover s).group)
    (fun s => rationalPoints.map (Z.cell s).e.hom)
    (fun s l => (W.FL s).j (rationalPoints.map (Z.cover s).π l))
    (fun s => (W.FL s).N) C.model.integralPoints
    (fun s l => twistedWeight (W.CS s).Rs (W.CS s).as ((W.CS s).data.sc.height l))
    Z.weight ?_ ?_ ?_ ?_ W.formula
  · intro s l
    rw [(W.face s).1]
    exact (Z.cell s).levi_map l
  · intro s t ht
    rw [(W.face s).2.1]
    exact (Z.cell s).radical_map t ht
  · intro a ha
    change a ∈ C.model.integralPoints.comap (rationalPoints.map (Cv.πD ≫ Cv.d))
    rw [Cv.level, ← D.level]
    exact ha
  · intro s l
    exact (Z.cell s).heightRow_weight (Y s) (W.CS s) rfl (h s) A.rootSet A.leviSpace
      (c s) l (LeviFaceHeightData.isPositiveOrthogonalSet_levi centralizerPositivityStatement
        A (unitOfModel C.model) Z.CH Z.actual (Z.levi s) (W.FL s) _)

include hf hc hz hcpr in
/-- The covering orbital integral of the restricted weight is the sum of
normalized Lie orbital integrals with geometric coefficients. -/
theorem integral :
    (lieDiscriminantFactor F z : ℂ) *
      (∫ q, ActionOrbital.orbitFunction (rationalPoints Cv.cover) z
        (ActionOrbital.unitTest (lattice D.S)) q *
        Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) q.out) ∂ν) =
      ∑ s, A.faceScalar s * (W.row Y h s).row.term (mL s) (c s) := by
  obtain ⟨S, hS⟩ := W.faces Y h mL (fun _ _ => 1) hf c z ν hc hz hcpr
  have he (q : LeftQuotient (stabilizer (rationalPoints Cv.cover) z)) :
      Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) q.out) = S.weight q := by
    rw [← hS, Quotient.out_eq]
  simp_rw [he]
  exact S.integral

end Heights
end CoverCells
end CentralizerArrangement
end Langlands.Endoscopy.Weighted
