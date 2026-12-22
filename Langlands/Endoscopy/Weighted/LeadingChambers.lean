import Langlands.Endoscopy.Weighted.LeadingBlock
import Langlands.Endoscopy.Weighted.ChartChambers
import Langlands.Endoscopy.Weighted.FacetWeightSplit
import Langlands.Endoscopy.Weighted.WeightFaceDescentSum
import Langlands.Endoscopy.Weighted.FacetFaceCharacter

/-! # Rational chambers at a leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

/-- Common Euclidean data for `G` and `H`. The split apartment of `H` is
embedded in that of `G` over the split centre of `M`. The arrangement `RH`
uses the roots of `H` itself. The auxiliary labels `R₀` in the ambient root
set are used only for the chamber correspondence. -/
structure LeadingFan (t : Transport R k) (S : Set D.I) (u : Transport T k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) where
  embedding : (u.flat e ∅) →ₗᵢ[ℝ] (t.flat e ∅)
  fixes : ∀ x : t.flat e S, ∃ y : u.flat e (S ∩ T),
    y.val = x.val ∧ embedding ⟨y.val, u.flat_anti e (Set.empty_subset _) y.property⟩ =
      ⟨x.val, t.flat_anti e (Set.empty_subset _) x.property⟩
  r : Finset (t.flat e ∅)
  roots : r = t.rootVectors e R
  b : Submodule ℝ (t.flat e ∅)
  flat : b = t.inside e S
  RH : Finset (t.flat e ∅)
  image : RH = (u.rootVectors e T).map ⟨embedding, embedding.injective⟩
  a : Submodule ℝ (t.flat e ∅)
  center : a = (u.inside e (S ∩ T)).map embedding.toLinearMap
  aH : Submodule ℝ (t.flat e ∅)
  padded : aH = a ⊔ (LinearMap.range embedding.toLinearMap)ᗮ
  R₀ : Finset (t.flat e ∅)
  labels : R₀ ⊆ r
  hR' : IsRootSet r
  hb : IsLeviSpace r b
  hR : IsRootSet RH
  ha : IsLeviSpace RH aH
  hba : b ≤ aH
  q : Finset (t.flat e ∅) → t.flat e ∅
  hq : ∀ Q ∈ faces r b, q Q ∈ b ∧ posSet r (q Q) = Q
  hz : ∀ Q ∈ faces r b,
    centralSpace (leviRoots r Q) ≤ centralSpace (leviRoots RH (posSet RH (q Q)))
  ξ : Finset (t.flat e ∅) → t.flat e ∅
  hξ : ∀ Q ∈ faces r b, IsTransverseOffset (leviRoots RH (posSet RH (q Q))) b aH (ξ Q)
  /-- Absolute Levi and parabolic roots for the ambient face. -/
  Tg : Finset (t.flat e ∅) → Set D.I
  pg : Finset (t.flat e ∅) → Set D.I
  hTg : ∀ Q ∈ faces r b, Tg Q = {i ∈ R | e (q Q).val (ratMap D.X (D.datum.root i)) = 0}
  hpg : ∀ Q ∈ faces r b, pg Q = {i ∈ R | 0 ≤ e (q Q).val (ratMap D.X (D.datum.root i))}
  /-- Absolute Levi and parabolic roots for the refinements in `H`. -/
  Tl : Finset (t.flat e ∅) → Submodule ℝ (t.flat e ∅) → Set D.I
  ql : Finset (t.flat e ∅) → Submodule ℝ (t.flat e ∅) → Set D.I
  sub : ∀ Q ∈ faces r b, ∀ L, dDescent b (centralSpace (leviRoots r Q)) aH L ≠ 0 →
    Tl Q L ⊆ Tg Q ∩ T ∧ ql Q L ⊆ pg Q ∩ T

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ : ToralPoint D ℚ} (H : Inherited.Centralized o u w₀)
  (f : LeadingFan t S u e)

namespace LeadingFan

/-- The difference of two face heights in ambient Levi coordinates. -/
def κ (Q : Finset (t.flat e ∅)) (h' : u.flat e (f.Tg Q ∩ T)) (h : t.flat e (f.Tg Q)) : f.b :=
  f.b.orthogonalProjectionOnto
    (⟨h.val, t.flat_anti e (Set.empty_subset _) h.property⟩ -
      f.embedding ⟨h'.val, u.flat_anti e (Set.empty_subset _) h'.property⟩)

/-- One pair of parabolics at a face, with commuting embeddings and
compatible restriction of heights from a chamber containing the face. -/
structure Pair (C : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i
    f.r f.R₀ f.b f.a) (Q : Finset (t.flat e ∅)) where
  G : Y.Parabolic (f.Tg Q) (f.pg Q)
  Hq : H.H.Parabolic (f.Tg Q ∩ T) (f.pg Q ∩ T)
  pair : ParabolicPair Y.base.model H.H.base.model H.j G.l Hq.l
  ambient : pair.Q = G.Q
  centralizer : pair.Q' = Hq.Q
  chamber : ∃ P ∈ parabolics f.r f.b, Q ⊆ P
  height : ∀ x, pair.Q.height x =
    ((C.pair (C.faceChamber chamber)).Q.height x).comp (characterRestrict G.j)
  height' : ∀ g', pair.Q'.height g' =
    ((C.pair (C.faceChamber chamber)).Q'.height g').comp (characterRestrict Hq.j)
  square : C.levi ≫ G.j = Hq.j ≫ pair.levi
  coord : ∀ h : rationalCharacters Y.M.G →+ ℝ, h.comp (characterRestrict G.j) = 0 →
    (C.coord h : t.flat e ∅) ∈ (faceSpace f.r f.b Q)ᗮ
  hκ : ∀ (h' : u.flat e (f.Tg Q ∩ T)) (h : t.flat e (f.Tg Q)),
    ∃ hm : rationalCharacters Y.M.G →+ ℝ,
      hm.comp (characterRestrict G.j) = G.L.eval t e h -
        (Hq.L.eval u e h').comp (characterRestrict pair.levi) ∧ C.coord hm = f.κ Q h' h

variable {H f}

/-- The pair in the form used to evaluate the offset factor. -/
def Pair.facePair {C : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i
    f.r f.R₀ f.b f.a} {Q : Finset (t.flat e ∅)} (Dq : f.Pair H C Q) : C.FacePair Q where
  L := Dq.G.L.G
  L' := Dq.Hq.L.G
  j := Dq.G.l
  j' := Dq.Hq.l
  pair := Dq.pair
  levi := Dq.G.j
  levi' := Dq.Hq.j
  chamber := Dq.chamber
  height := Dq.height
  height' := Dq.height'
  square := Dq.square
  coord := Dq.coord

variable (H f)

/-- A realization of the common faces and chamber heights over one field. -/
structure Charts where
  C : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i f.r f.R₀ f.b f.a
  ambient : C.ambient = Y.parabolics
  centralizer : C.centralizer = H.H.parabolics
  levi : C.levi = H.i
  coord : ∀ h : t.flat e S, (C.coord (Y.M.eval t e h) : t.flat e ∅).val = h.val
  isometry : Y.M.ChamberIsometry t e Y.height R C
  hpos : ∀ g, IsPositiveOrthogonalSet f.r f.b (-C.ambientHeight g)
  face : ∀ Q ∈ faces f.r f.b, f.Pair H C Q
  Hc : rationalPoints H.H.C.G → Finset (t.flat e ∅) → f.aH
  hunder : ∀ g, HeightsUnder f.r f.RH f.b f.aH (C.restrictedHeight g) (Hc g)
  hH' : ∀ g, IsPositiveOrthogonalSet f.r f.b (-C.restrictedHeight g)
  hH : ∀ g, IsPositiveOrthogonalSet f.RH f.aH (-(Hc g))
  J : ∀ Q L, dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0 →
    H.H.Parabolic (f.Tl Q L) (f.ql Q L)
  X : ∀ Q L (hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0),
    (J Q L hd).FaceChambers (leviRoots f.RH (posSet f.RH (f.q Q))) f.aH
      (descentSection (leviRoots f.RH (posSet f.RH (f.q Q))) f.b
        (centralSpace (leviRoots f.r Q)) (f.ξ Q) L)
  hX : ∀ g, ∀ Q ∈ faces f.r f.b, ∀ L
    (hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0) (c : (J Q L hd).Chambers),
    Hc g (posSet f.RH (f.q Q) ∪ ((X Q L hd).chamber c).val.val) =
      (X Q L hd).coord ((H.H.parabolics.chart c.val).height g)

end LeadingFan

/-- A single chamber arrangement for the two fields at an aligned leading
centralizer, with the parabolic pairs and the rational descent sections. -/
def LeadingChambersStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Admissible v₀ 0 →
  ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Z : ToralPoint D (AlgebraicClosure k)}, ∀ h : remainingRoots R Z ⊂ R,
  ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
  ∀ {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}
    {H : Inherited.Centralized o u w₀} {H' : Inherited.Centralized o' u w₀}
    {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G}
    {g' : GeometricLie.Points (SeparableClosure F') Y'.M.G},
    u.Invariant e → u.Admissible w₀ 0 → Y.M.PairedTransporters Y'.M g g' → s.Restricts u h.1 →
    H.H.M.PairedTransporters H'.H.M H.h H'.h →
    (∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) →
  H.Aligned h.1 s g → H'.Aligned h.1 s g' →
    ∃ f : LeadingFan t S u e, Nonempty (f.Charts H) ∧ Nonempty (f.Charts H')

end Langlands.Endoscopy.Weighted.Facet
