import Langlands.Endoscopy.Weighted.CellHeightTransport
import Langlands.Endoscopy.Weighted.RamifiedCoverTransfer

/-! # Compact conjugation on the integral faces of the cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)
  {N₀ : DiagramPinned F (SeparableClosure F)} [IsAffine N₀.group.X.left]
  [IsAffine M₀.group.X.left] (V : LiePinnedCover M₀ N₀)
  {H₀ : LocalFieldIntegralModel F N₀.group} (g : N₀.integralPoints H₀)

/-- A lift on a face, compatible on the common Levi with the ambient action.
    This does not specify any permutation or correction of representatives. -/
structure FaceAction (W : Z.Heights) (t : A.faceIndices) where
  α : rationalPoints (D.S.cellLevi (Z.cell t).χ) ≃ₜ* rationalPoints (D.S.cellLevi (Z.cell t).χ)
  φ : Space (D.S.cellLevi (Z.cell t).χ) ≃ₗ⁅F⁆ Space (D.S.cellLevi (Z.cell t).χ)
  action : ∀ l v, φ (l • v) = α l • φ v
  lattice : ∀ v, Lie.targetMapLieHom (D.S.cellLeviHom (Z.cell t).χ) F (φ v) ∈ RationalLie.lattice D.S ↔
    Lie.targetMapLieHom (D.S.cellLeviHom (Z.cell t).χ) F v ∈ RationalLie.lattice D.S
  iwasawa : (W.CS t).data.sc.IwasawaMap
  level : ∀ l, iwasawa.map l ∈ (Z.Us t).K → l ∈ (Z.Us t).K
  intertwines : ∀ l, rationalPoints.map (Z.cell t).e.hom (α l) =
    iwasawa.map (rationalPoints.map (Z.cell t).e.hom l)
  common : ∀ Y, ∃ Y',
    φ (Lie.targetMapLieHom (Z.cell t).rS F Y) = Lie.targetMapLieHom (Z.cell t).rS F Y' ∧
    V.differential (R.vector Y') = g.val • V.differential (R.vector Y)

namespace FaceAction

variable {R V g} {t : A.faceIndices} (B₁ : R.FaceAction V g W t)
  {c c' : X₀.I}
  (h : g.val • V.differential (R.point c) ∈ orbit V.rationalImage (V.differential (R.point c')))

include h in
theorem correction : ∃ a : rationalPoints Cv.leviSc,
    rationalPoints.map (Z.cell t).rS a • B₁.φ (((Z.cell t).points X₀).point c) =
      ((Z.cell t).points X₀).point c' := by
  obtain ⟨Y, he, hY⟩ := B₁.common (X₀.point c)
  change V.differential (R.vector Y) = g.val • V.differential (R.point c) at hY
  rw [← hY, V.differential_mem_orbit_iff] at h
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := (rationalPoints.mapEquiv R.iso).surjective b⁻¹
  have hp : a • Y = X₀.point c' := by
    apply R.vector.injective
    change Lie.targetMapLieHom R.iso.hom F (a • Y) = R.point c'
    rw [← LeviDescentActual.smul_targetMapLieHom]
    change rationalPoints.map R.iso.hom a = b⁻¹ at ha
    change rationalPoints.map R.iso.hom a • R.vector Y = R.point c'
    change b • R.point c' = R.vector Y at hb
    rw [ha, ← hb, inv_smul_smul]
  refine ⟨a, ?_⟩
  change _ • B₁.φ (Lie.targetMapLieHom (Z.cell t).rS F (X₀.point c)) =
    Lie.targetMapLieHom (Z.cell t).rS F (X₀.point c')
  rw [he, LeviDescentActual.smul_targetMapLieHom, hp]

include h in
def motion : ((Z.cell t).points X₀).Motion (W.CS t).data.sc
    (rationalPoints.map (Z.cell t).e.hom) c c' where
  α := B₁.α
  φ := B₁.φ
  action := B₁.action
  level := by
    intro l
    rw [(Z.cell t).level_iff, (Z.cell t).level_iff, B₁.intertwines]
    exact ⟨B₁.level _, B₁.iwasawa.level _⟩
  lattice := B₁.lattice
  r := rationalPoints.map (Z.cell t).rS (B₁.correction h).choose
  point := (B₁.correction h).choose_spec
  levi := by
    rw [(W.CS t).actual.2.2.1]
    refine ⟨(B₁.correction h).choose, ?_⟩
    simp only [CentralizerCover.TorusModel.Cell.rS, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Category.comp_id]
  iwasawa := B₁.iwasawa
  intertwines := B₁.intertwines

def change : (W.rows X₀ t).row.ClassAutomorphism c c' :=
  (B₁.motion h).change (fun l hl => ((Z.cell t).level_iff l).mp hl)
    (fun i => by
      rw [(W.CS t).actual.2.2.1]
      exact (Z.cell t).stabilizer_le _ ((Z.cell t).points_inLevi X₀) i)

variable (N : W.Measures X₀ m)

def transport (hm : ((N.row t).dt c).map (B₁.change h).onStabilizer = (N.row t).dt c') :
    (W.rows X₀ t).row.TermTransport (N.row t) c c' := by
  let χ := (Z.cell t).χ
  let L₀ := (W.rows X₀ t).row
  let : SecondCountableTopology L₀.G := rationalPoint_secondCountableTopology F (D.S.cellLevi χ)
  have hL := dynamicCentralizerReductive F Cv.cover Cv.group (D.S.genericCocharacter χ)
    (D.S.cellLevi χ) (D.S.cellLeviHom χ) (D.S.cellLeviHom_closed χ)
    (D.S.isRepresentedBy_cellLeviHom χ)
  let : L₀.dg.IsMulRightInvariant := haar_right hL ((Z.cell t).points X₀).dl
  exact (B₁.change h).transport (N.row t) hm

def ofStandard (hm : (N.row t).Standard) :
    (W.rows X₀ t).row.TermTransport (N.row t) c c' :=
  (B₁.motion h).ofStandard (fun l hl => ((Z.cell t).level_iff l).mp hl)
    (fun i => by
      rw [(W.CS t).actual.2.2.1]
      exact (Z.cell t).stabilizer_le _ ((Z.cell t).points_inLevi X₀) i)
    Cv.group (N.row t) hm

end FaceAction

variable (N : W.Measures X₀ m) (E : ∀ (g : N₀.integralPoints H₀) t, R.FaceAction V g W t)

theorem preservesTerms_of_map (hm : ∀ (g : N₀.integralPoints H₀) (c c' : X₀.I)
    (h : g.val • V.differential (R.point c) ∈ orbit V.rationalImage (V.differential (R.point c')))
    t, ((N.row t).dt c).map ((E g t).change h).onStabilizer = (N.row t).dt c') :
    R.PreservesTerms V N (H₀ := H₀) :=
  fun g c c' h t => ⟨(E g t).transport h N (hm g c c' h t)⟩

include E in
theorem preservesTerms_of_standard (hm : ∀ t, (N.row t).Standard) :
    R.PreservesTerms V N (H₀ := H₀) :=
  fun g _ _ h t => ⟨(E g t).ofStandard h N (hm t)⟩

end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
