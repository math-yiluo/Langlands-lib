import Langlands.Endoscopy.Weighted.CellFaces
import Langlands.Endoscopy.Weighted.FaceCell
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.Endoscopy.Weighted.LeviCoverWeightProof

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w k w'

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace TwistedHeightData

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E} (D : TwistedHeightData B U M R a)

/-- Base chamber for subtracting a common translation. -/
def baseChamber (R : Finset E) (a : Submodule ℝ E) : parabolics R a :=
  ⟨posSet R (exists_regular_point R a).choose,
    mem_parabolics_iff.mpr ⟨_, (exists_regular_point R a).choose_spec, rfl⟩⟩

/-- Project the negative height to the full relative space. -/
def vertex (g : rationalPoints G) (p : parabolics R a) : relativeSpace R a :=
  (relativeSpace R a).orthogonalProjectionOnto (↑(-D.height g p.val) : E)

def centered (g : rationalPoints G) (p : parabolics R a) : relativeSpace R a :=
  -D.vertex g (baseChamber R a) + D.vertex g p

theorem centered_left (m : rationalPoints M) (g : rationalPoints G) :
    D.centered (D.embedM m * g) = D.centered g := by
  have h (p : parabolics R a) : D.height (D.embedM m * g) p.val =
      D.leviHeight m + D.height g p.val := by
    simpa only [mul_one] using D.height_mul p.property m g U.K.one_mem
  funext p
  simp only [centered, vertex, h, neg_add, Submodule.coe_add, map_add]
  abel

theorem centered_right (g : rationalPoints G) {k : rationalPoints G} (hk : k ∈ U.K) :
    D.centered (g * k) = D.centered g := by
  funext p
  simp only [centered, vertex, D.height_right g hk]

/-- The translated vertices on any left quotient whose subgroup maps
into the Levi. -/
def quotientVertices {J : Type*} [Group J] (e : J →* rationalPoints G) (T : Subgroup J)
    (hT : T ≤ D.embedM.range.comap e) : LeftQuotient T → parabolics R a → relativeSpace R a :=
  descend T (fun l => D.centered (e l)) (by
    intro t l
    obtain ⟨m, hm⟩ := hT t.property
    rw [map_mul, ← hm, D.centered_left])

section Volume
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

omit [IsAffine M.X.left] in
theorem centered_weight (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (g : rationalPoints G) (hpos : IsPositiveOrthogonalSet R a (-D.height g)) :
    (arthurWeight volume (D.centered g) : ℂ) = twistedWeight R a (D.height g) := by
  unfold centered
  rw [arthurWeight_add_const, weightHull R a hR ha _ hpos]
  rfl

end Volume
end TwistedHeightData

namespace RationalLie

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left]
  (S : IntegralModel ↥𝒪[F] F H)
  (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ S.group)
  [IsAffine (S.cellLevi χ).X.left] [IsAffineHom (S.cellLevi χ).X.hom]

/-- The class and Haar data of a cell, before specifying its weights. -/
structure CellPoints where
  dl : Measure (rationalPoints (S.cellLevi χ))
  [haar : dl.IsHaarMeasure]
  mass : dl (rationalPoints.map (S.cellLeviHom χ) ⁻¹' S.integralPoints) = 1
  C : Type k
  [finite : Finite C]
  point : C → Space (S.cellLevi χ)
  closed : ∀ c, IsClosed (stabilizer (rationalPoints (S.cellLevi χ)) (point c) :
    Set (rationalPoints (S.cellLevi χ)))

attribute [instance] CellPoints.haar CellPoints.finite

namespace CellPoints

variable {S χ} (P : CellPoints.{u,k} S χ)
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E} (D : TwistedHeightData B U M R a)
  (e : rationalPoints (S.cellLevi χ) →* rationalPoints G)
  (hK : ∀ l, rationalPoints.map (S.cellLeviHom χ) l ∈ S.integralPoints → e l ∈ U.K)
  (hT : ∀ c, stabilizer (rationalPoints (S.cellLevi χ)) (P.point c) ≤ D.embedM.range.comap e)

/-- Equip the Levi points with translated, projected negative heights and
Euclidean volume. -/
def heights (hK : ∀ l, rationalPoints.map (S.cellLeviHom χ) l ∈ S.integralPoints → e l ∈ U.K)
    (hT : ∀ c, stabilizer (rationalPoints (S.cellLevi χ)) (P.point c) ≤ D.embedM.range.comap e) :
    CellRow.{u,w,w,k} S χ := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact {
    dl := P.dl
    mass := P.mass
    C := P.C
    point := P.point
    closed := P.closed
    I := parabolics R a
    V := relativeSpace R a
    dv := volume
    Y := fun c => D.quotientVertices e _ (hT c)
    right := fun _ l m hm p => congrFun (by
      rw [map_mul]
      exact D.centered_right (e l) (hK m hm) : D.centered (e (l * m)) = D.centered (e l)) p }

theorem heights_weight (hR : IsRootSet R) (ha : IsLeviSpace R a) (c : P.C)
    (l : rationalPoints (S.cellLevi χ)) (hpos : IsPositiveOrthogonalSet R a (-D.height (e l))) :
    (arthurWeight (P.heights D e hK hT).dv
      ((P.heights D e hK hT).Y c (Quotient.mk _ l)) : ℂ) = twistedWeight R a (D.height (e l)) :=
  D.centered_weight hR ha (e l) hpos

end CellPoints
end RationalLie

namespace CentralizerCover.TorusModel.Cell

open RationalLie Langlands.AlgebraicGeometry.PointTopology

variable  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {Cv : CentralizerCover L}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E} {FLv : FaceLevi Rr V Q}
  {D : TorusModel Cv} {FC : FaceCover Cv FLv} (d : D.Cell FC)
  (Y : CellPoints.{u,k} D.S d.χ)

/-- The ambient stabilizer lies in the preimage of the common Levi. -/
def InLevi : Prop := ∀ c : Y.C, stabilizer (rationalPoints Cv.cover)
  (Lie.targetMapLieHom (D.S.cellLeviHom d.χ) F (Y.point c)) ≤
    (rationalPoints.map Cv.iR).range

theorem stabilizer_le (h : d.InLevi Y) (c : Y.C) :
    stabilizer (rationalPoints (D.S.cellLevi d.χ)) (Y.point c) ≤
      (rationalPoints.map FC.rS).range.comap (rationalPoints.map d.e.hom) := by
  intro l hl
  have hm : rationalPoints.map (D.S.cellLeviHom d.χ) l ∈
      stabilizer (rationalPoints Cv.cover) (Lie.targetMapLieHom (D.S.cellLeviHom d.χ) F
        (Y.point c)) := by
    rw [mem_stabilizer_iff, LeviDescentActual.smul_targetMapLieHom, mem_stabilizer_iff.mp hl]
  obtain ⟨r, hr⟩ := h c hm
  refine ⟨r, ?_⟩
  have : Mono FC.incl.hom.hom := FC.represents.1
  apply (cancel_mono FC.incl.hom.hom).mp
  change rationalPoints.map FC.incl (rationalPoints.map FC.rS r) =
    rationalPoints.map FC.incl (rationalPoints.map d.e.hom l)
  rw [← FC.inLevi, ← d.incl] at hr
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using hr

variable [FiniteDimensional ℝ E]
  {UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group)))}
  {HL : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))) UL
    L.R (leviRoots R Q) (Rr.subtorusSpace V.f)}
  {Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FC.group)))}
  (CS : LeviCoverHeights FC HL Us)
  (hK : Us.K = Cv.model.integralPoints.comap (rationalPoints.map FC.incl))
  (h : d.InLevi Y)

/-- The actual row for a face of the centralizer, with the prescribed
height data on the inverse image of its Levi. -/
def heightRow (hK : Us.K = Cv.model.integralPoints.comap (rationalPoints.map FC.incl))
    (h : d.InLevi Y) : CellRow.{u,w',w',k} D.S d.χ :=
  Y.heights CS.data.sc (rationalPoints.map d.e.hom)
    (fun l hl => by rw [hK]; exact (d.level_iff l).mp hl)
    (fun c => by rw [CS.actual.2.2.1]; exact d.stabilizer_le Y h c)

/-- Positivity downstairs suffices to identify the individual Arthur
weight on the cell with the chamber sum on the covering Levi. -/
theorem heightRow_weight (hR : IsRootSet R) (ha : IsLeviSpace R (Rr.subtorusSpace V.f))
    (c : Y.C) (l : rationalPoints (D.S.cellLevi d.χ))
    (hpos : IsPositiveOrthogonalSet (leviRoots R Q) (Rr.subtorusSpace V.f)
      (-HL.height (rationalPoints.map FC.π (rationalPoints.map d.e.hom l)))) :
    (arthurWeight (d.heightRow Y CS hK h).dv
      ((d.heightRow Y CS hK h).Y c (Quotient.mk _ l)) : ℂ) =
      twistedWeight CS.Rs CS.as (CS.data.sc.height (rationalPoints.map d.e.hom l)) := by
  have hQ := FLv.mem_faces
  have ha' := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have hp := CS.data.comparison.isPositiveOrthogonalSet (Hs :=
    CS.data.sc.height (rationalPoints.map d.e.hom l)) ha' hpos (fun x hx => by
      rw [CS.data.height_map ha' _ hx, CS.actual.1])
  exact CS.data.sc.centered_weight (CS.data.comparison.isRootSet (isRootSet_leviRoots hR hQ))
    (CS.data.comparison.isLeviSpace ha') _ hp

end CentralizerCover.TorusModel.Cell
end Langlands.Endoscopy.Weighted
