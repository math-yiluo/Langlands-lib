import Langlands.Endoscopy.Weighted.CoverCells
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.TorusElementCentralizer
import Langlands.GroupScheme.Rational.GenericTorusCocharacter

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

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A commutative centralizer of a vector in the Lie algebra of a torus
centralizer lies in that subgroup, on every test scheme. -/
theorem toralCentralizer_le {J R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom J.X.hom] [IsAffineHom R.X.hom]
    {A T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.toGrp.X.hom]
    {a : A.toGrp ⟶ J} {r : R ⟶ J} (hr : (torusCentralizer a).IsRepresentedBy r)
    {x : Space J} (hx : x ∈ LinearMap.range (Lie.targetMapLinear r F))
    {t : T.toGrp ⟶ J} (ht : (Lie.elementCentralizer J x.toMul).IsRepresentedBy t) :
    Lie.elementCentralizer J x.toMul ≤ SubgroupFunctor.range r := by
  rw [← SubgroupFunctor.lie_eq_range _ F _ hr] at hx
  have h := (Lie.range_le_elementCentralizer_iff_mem_torusCentralizerLie a x.toMul).mpr hx
  rw [hr.2]
  intro U g hg V u y
  have h₁ := (Lie.elementCentralizer J x.toMul).comp_mem u hg
  have h₂ := h V (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  rw [← ht.2] at h₁ h₂
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp h₁
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp h₂
  rw [← hs, ← hz]
  show (s ≫ t.hom.hom) * (z ≫ t.hom.hom) = (z ≫ t.hom.hom) * (s ≫ t.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

namespace CentralizerCover

variable  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {Cv : CentralizerCover L}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}

theorem group (Cv : CentralizerCover L) : IsConnectedReductive Cv.cover :=
  Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive

theorem exists_common_cocharacter (Cv : CentralizerCover L)
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) :
    ∃ a : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Cv.cover,
      (torusCentralizer a).IsRepresentedBy Cv.iR := by
  have : Smooth P.D.X.hom := Cv.isCover.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := V.split.exists_cocharacter_centralizer (CommGroupScheme.groupHom V.f ≫ i₀)
  obtain ⟨a, ha, -⟩ := CoverPreimage.exists_preimage_cocharacter Cv.isCover _
    (hν.symm ▸ V.centralizer) Cv.representsR
  exact ⟨a ≫ Cv.iR, by rw [torusCentralizer_gm_eq_dynamicCentralizer]; exact ha⟩

/-- The ambient vector comes from the common Levi and its full scheme
centralizer is represented by a maximal torus. -/
def Toral (Cv : CentralizerCover L) (x : Space Cv.cover) : Prop :=
  x ∈ LinearMap.range (Lie.targetMapLinear Cv.iR F) ∧
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (t : S.toGrp ⟶ Cv.cover),
      IsMaximalTorus t ∧ (Lie.elementCentralizer Cv.cover x.toMul).IsRepresentedBy t

theorem Toral.le {x : Space Cv.cover} (h : Cv.Toral x)
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) :
    Lie.elementCentralizer Cv.cover x.toMul ≤ SubgroupFunctor.range Cv.iR := by
  obtain ⟨a, ha⟩ := Cv.exists_common_cocharacter V
  obtain ⟨hx, S, t, -, ht⟩ := h
  exact toralCentralizer_le ha hx ht

theorem Toral.stabilizer_le {x : Space Cv.cover} (h : Cv.Toral x)
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) :
    stabilizer (rationalPoints Cv.cover) x ≤ (rationalPoints.map Cv.iR).range := by
  rw [stabilizer_eq_elementCentralizer]
  exact h.le V _

theorem Toral.lie_le {x : Space Cv.cover} (h : Cv.Toral x)
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    (z : Space Cv.cover) (hz : ⁅x, z⁆ = 0) :
    z ∈ LinearMap.range (Lie.targetMapLinear Cv.iR F) := by
  have : Smooth Cv.cover.X.hom := Cv.group.smooth
  have hr : (SubgroupFunctor.range Cv.iR).IsRepresentedBy Cv.iR := ⟨Cv.representsR.1, rfl⟩
  rw [← SubgroupFunctor.lie_eq_range _ F _ hr]
  exact h.le V _ (Lie.mem_elementCentralizerLie_of_lie_eq_zero Cv.cover x z hz)

/-- Common rational representatives before embedding in any of the faces. -/
structure Representatives (Cv : CentralizerCover L) where
  I : Type k
  [finite : Finite I]
  point : I → Space Cv.leviSc
  toral : ∀ c, Cv.Toral (Lie.targetMapLieHom Cv.iR F (point c))
  regular : ∀ c, lieDiscriminant F (Lie.targetMapLieHom Cv.iR F (point c)) ≠ 0

attribute [instance] Representatives.finite

def Representatives.image (X : Cv.Representatives) (c : X.I) :=
  Lie.targetMapLieHom Cv.iR F (X.point c)

namespace TorusModel.Cell

variable
  {Q : Finset E} {FLv : FaceLevi Rr V Q}
  {D : TorusModel Cv} {FC : FaceCover Cv FLv} (d : D.Cell FC)
  (Y : CellPoints.{u,k} D.S d.χ)

/-- The common Levi maps to the Levi of the integral cocharacter. -/
def rS : Cv.leviSc ⟶ D.S.cellLevi d.χ := FC.rS ≫ d.e.inv

theorem rS_incl : d.rS ≫ D.S.cellLeviHom d.χ = Cv.iR := by
  rw [rS, ← d.incl, Category.assoc, Iso.inv_hom_id_assoc, FC.inLevi]

theorem rS_points (r : rationalPoints Cv.leviSc) :
    rationalPoints.map (D.S.cellLeviHom d.χ) (rationalPoints.map d.rS r) =
      rationalPoints.map Cv.iR r := by
  rw [← d.rS_incl]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem rS_lie (x : Space Cv.leviSc) :
    Lie.targetMapLieHom (D.S.cellLeviHom d.χ) F (Lie.targetMapLieHom d.rS F x) =
      Lie.targetMapLieHom Cv.iR F x := by
  rw [← d.rS_incl, Lie.targetMapLieHom_comp]
  rfl

/-- If the ambient stabilizer comes from the common Levi, the whole
stabilizer is already visible in the cocharacter Levi. -/
theorem stabilizer_eq (h : d.InLevi Y) (c : Y.C) :
    (stabilizer (rationalPoints (D.S.cellLevi d.χ)) (Y.point c)).map
        (rationalPoints.map (D.S.cellLeviHom d.χ)) = stabilizer (rationalPoints Cv.cover)
      (Lie.targetMapLieHom (D.S.cellLeviHom d.χ) F (Y.point c)) := by
  refine le_antisymm (stabilizer_map_le _ _ (LeviDescentActual.smul_targetMapLieHom _) _) ?_
  intro g hg
  obtain ⟨r, rfl⟩ := h c hg
  refine ⟨rationalPoints.map d.rS r, mem_stabilizer_iff.mpr ?_, d.rS_points r⟩
  have : Mono (D.S.cellLeviHom d.χ).hom.hom := (D.S.isRepresentedBy_cellLeviHom d.χ).1
  apply Lie.targetMapLinear_injective (D.S.cellLeviHom d.χ) F
  rw [mem_stabilizer_iff, ← d.rS_points, LeviDescentActual.smul_targetMapLieHom] at hg
  exact hg

/-- A centralizer in the Lie algebra of the common Levi is contained in
that of each face. -/
theorem centralizer_le (x : Space Cv.cover) (h : ∀ z : Space Cv.cover, ⁅x, z⁆ = 0 →
    z ∈ LinearMap.range (Lie.targetMapLinear Cv.iR F)) :
    ∀ z : Space Cv.cover, ⁅x, z⁆ = 0 →
      z ∈ LinearMap.range (Lie.targetMapLinear (D.S.cellLeviHom d.χ) F) := by
  intro z hz
  obtain ⟨y, rfl⟩ := h z hz
  exact ⟨Lie.targetMapLieHom d.rS F y, d.rS_lie y⟩

/-- The integral subgroup in the cocharacter Levi, as a compact set of
positive Haar measure. -/
def level : _root_.TopologicalSpace.PositiveCompacts (rationalPoints (D.S.cellLevi d.χ)) := by
  let U := CentralizerArrangement.unitOn D.S (D.S.cellLeviHom d.χ) (D.S.cellLeviHom_closed d.χ)
  exact { carrier := U.K
          isCompact' := U.isCompact
          interior_nonempty' := by rw [U.isOpen.interior_eq]; exact ⟨1, U.K.one_mem⟩ }

variable (X₀ : Cv.Representatives.{u,v,w,k})

/-- The cell row uses the common rational representatives and gives
the pullback of the integral subgroup volume one. -/
def points : CellPoints.{u,k} D.S d.χ := by
  letI := rationalPoint_locallyCompactSpace F (D.S.cellLevi d.χ)
  exact {
    dl := Measure.haarMeasure d.level
    mass := Measure.haarMeasure_self (K₀ := d.level)
    C := X₀.I
    point c := Lie.targetMapLieHom d.rS F (X₀.point c)
    closed c := (stabilizerStatement (D.S.cellLevi d.χ) _).1 }

theorem points_image (c : X₀.I) :
    Lie.targetMapLieHom (D.S.cellLeviHom d.χ) F ((d.points X₀).point c) = X₀.image c :=
  d.rS_lie (X₀.point c)

theorem points_inLevi : d.InLevi (d.points X₀) := by
  intro c
  rw [d.points_image X₀ c]
  exact (X₀.toral c).stabilizer_le V

theorem points_stabilizer (c : X₀.I) :
    (stabilizer (rationalPoints (D.S.cellLevi d.χ)) ((d.points X₀).point c)).map
      (rationalPoints.map (D.S.cellLeviHom d.χ)) =
        stabilizer (rationalPoints Cv.cover) (X₀.image c) := by
  rw [d.stabilizer_eq _ (d.points_inLevi X₀) c, d.points_image X₀ c]

/-- Embedding for the class comparison with the common Levi. -/
def lieEmbedding : Space Cv.leviSc ↪ Space (D.S.cellLevi d.χ) where
  toFun := Lie.targetMapLieHom d.rS F
  inj' := by
    intro x y h
    have : Mono Cv.iR.hom.hom := Cv.representsR.1
    apply Lie.targetMapLinear_injective Cv.iR F
    change Lie.targetMapLieHom Cv.iR F x = Lie.targetMapLieHom Cv.iR F y
    rw [← d.rS_lie, ← d.rS_lie, h]

theorem points_centralizer (c : X₀.I) :
    ∀ z : Space Cv.cover, ⁅X₀.image c, z⁆ = 0 →
      z ∈ LinearMap.range (Lie.targetMapLinear (D.S.cellLeviHom d.χ) F) :=
  d.centralizer_le _ ((X₀.toral c).lie_le V)

end TorusModel.Cell
end CentralizerCover
end Langlands.Endoscopy.Weighted
