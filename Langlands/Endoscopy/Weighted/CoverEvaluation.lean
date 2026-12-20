import Langlands.Endoscopy.Weighted.CoverMeasures
import Langlands.Endoscopy.Weighted.ToralOrbitClosed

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

open SimultaneousTransfer _root_.Topology

namespace CentralizerArrangement.CoverCells.Heights

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  (W : Z.Heights) (X₀ : Cv.Representatives.{u,v,w,k})

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
universe a b d e l s

variable {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,e,l} F} {q : Q.L.rows.regular}
  (S : SurvivingClasses Q q J)

/-- Identify the refined indices of every twist with the common rational
representatives before embedding in any face. -/
structure Alignment where
  ω : Q.R.G →* ℂˣ
  R : ∀ y, SCRefinement.{a,u,s} Q.R.G (J y)
  levi : ∀ y, (R y).incl.range ≤ Q.M
  index : ∀ y, (Σ x, (R y).orbit x) ≃ X₀.I
  incl : ∀ y, (R y).W ↪ Space Cv.leviSc
  point : ∀ y c, X₀.point (index y c) =
    incl y (scOrbitPoint (R y).π (R y).pr (R y).X c)
  κ : Fin n → ℂˣ

namespace Measures

variable {W X₀} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}
  (N : W.Measures X₀ m) (δ : A.faceIndices → X₀.I → ℂ)
  (B₀ : Alignment X₀ (Q := Q) (J := J))

/-- The same bijection for each twist is used on every Levi face. -/
def descent : ClassDescent S (N.family δ).W where
  ω := B₀.ω
  A := B₀.R
  levi := B₀.levi
  classes y _ := B₀.index y
  embed y t := (B₀.incl y).trans (Z.cell t).lieEmbedding
  points y t c := congrArg (Z.cell t).lieEmbedding (B₀.point y c)
  κ := B₀.κ

variable [CharZero F] (hf : CellFaceStatement.{u,w',w',k}) (hc : ToralOrbitClosedStatement.{u})

include hf hc in
/-- Specialize the closed orbit and face theorems to a common rational representative. -/
theorem eval_faces (c : X₀.I) :
    ∃ R : LieDescentRow.Faces (N.family δ).W (fun _ => c) (X₀.image c) (m c).ν (lattice D.S),
      ∀ g, R.weight (Quotient.mk _ g) = Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) g) := by
  have := adjoint_continuous Cv.cover
  obtain ⟨T₀,t,ht,he⟩ := (X₀.toral c).2
  exact N.faces δ hf c (hc Cv.cover Cv.group _ (X₀.regular c) T₀ t ht he)

variable (y : Fin n) (x : J y)

/-- The class in the common Levi selected by one double coset. -/
abbrev label (c : (B₀.R y).orbit x) := B₀.index y ⟨x,c⟩

local instance centralizerAction : MulAction (rationalPoints P.D) (Space P.D) :=
  rationalAdjoint P.D

local instance centralizerLieRing : LieRing (Space P.D) :=
  Lie.instAffineKernelLieRing (R := CommRingCat.of F) P.D (A := F)

local instance centralizerLieAlgebra : LieAlgebra F (Space P.D) :=
  Lie.instAffineKernelLieAlgebra (R := CommRingCat.of F) P.D (A := F)

variable (r : (B₀.R y).R →* rationalPoints P.D)
  (p : Space P.D → Space Cv.cover) (Y : Space P.D)
  (hp : ∀ g : (B₀.R y).R, Lie.targetMapLieHom Cv.iR F
    (B₀.incl y ((B₀.R y).pr (g • (B₀.R y).X x))) = p (r g • Y))

include hp in
omit [IsAffineHom M.X.hom] [CharZero F] in
theorem projected_point (c : (B₀.R y).orbit x) :
    X₀.image (label B₀ y x c) =
      p ((RefinedUnit.rep r (B₀.R y).π ((B₀.R y).X x) c).val⁻¹ • Y) := by
  let g := scOrbitTransporter (B₀.R y).π ((B₀.R y).X x) c
  unfold CentralizerCover.Representatives.image label
  rw [B₀.point]
  change Lie.targetMapLieHom Cv.iR F (B₀.incl y (g⁻¹ • (B₀.R y).pr ((B₀.R y).X x))) =
    p ((r g)⁻¹ • Y)
  rw [← (B₀.R y).equivariant, hp, map_inv]

include hp in
omit [IsAffineHom M.X.hom] [CharZero F] in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
/-- Every refined representative has the same discriminant as the initial
Lie element when the projection splits off a central summand. -/
theorem projected_discriminant
    (hd : Function.Injective (Lie.targetMapLieHom (Cv.πD ≫ Cv.d) F))
    (hz : ∀ U V : Space P.D, ⁅U - Lie.targetMapLieHom (Cv.πD ≫ Cv.d) F (p U), V⁆ = 0)
    (c : (B₀.R y).orbit x) :
    lieDiscriminantFactor F Y = lieDiscriminantFactor F (X₀.image (label B₀ y x c)) := by
  let f := Lie.targetMapLieHom (Cv.πD ≫ Cv.d) F
  let g := (RefinedUnit.rep r (B₀.R y).π ((B₀.R y).X x) c).val⁻¹
  let v := g • Y
  have hs : CentralProjection.SpansModuloCenter f := fun a => ⟨p a, hz a⟩
  have h := CentralProjection.lieFactors.{u,u,u,0,0}.1 F f hd hs
    (v - f (p v)) (hz v) (conjugation P.D g) Y (p v)
    (sub_add_cancel v (f (p v))).symm
  rw [projected_point B₀ y x r p Y hp c]
  unfold lieDiscriminantFactor
  rw [h]

include hf hc in
set_option maxHeartbeats 900000 in
/-- Full family of witnesses for the face and height fields of `IntegralData`. -/
theorem class_faces :
    ∃ R : ∀ c : (B₀.R y).orbit x, LieDescentRow.Faces (N.family δ).W
        (fun t => (N.descent S δ B₀).classes y t ⟨x,c⟩)
        (X₀.image (label B₀ y x c)) (m (label B₀ y x c)).ν (lattice D.S),
      ∀ c g, (R c).weight (Quotient.mk _ g) = Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) g) := by
  have H (c : (B₀.R y).orbit x) := N.eval_faces δ hf hc (label B₀ y x c)
  exact ⟨fun c => (H c).choose, fun c => (H c).choose_spec⟩

end Measures
end CentralizerArrangement.CoverCells.Heights
end Langlands.Endoscopy.Weighted
