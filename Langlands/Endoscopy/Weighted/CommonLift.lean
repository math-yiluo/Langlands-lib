import Langlands.Endoscopy.Weighted.CommonPosition
import Langlands.Endoscopy.Weighted.CoverJordanInclusions
import Langlands.Endoscopy.Weighted.CoverAgreement

/-! # The covering map at a twist and the projected Lie representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i) (J : D₀.Refined)

/-- The identification of the smaller covering Levi with the inverse
image in the simply connected cover at this twist. -/
structure CoverMap where
  face : N.Face
  fits : N.Fits
  cv : CentralizerCover (face.toLevi fits)
  e : D₀.upper.group ≅ cv.leviSc
  square : e.hom ≫ cv.πR = D₀.shift.small.f

namespace CoverMap
variable {N} (U₁ : N.CoverMap)

def embed : D₀.upper.lie ↪ Space U₁.cv.leviSc := (Lie.targetEquiv U₁.e F).toEmbedding

theorem comp : U₁.e.hom ≫ U₁.cv.iR ≫ U₁.cv.πD ≫ U₁.cv.d = D₀.shift.small.f ≫ N.small := by
  rw [← U₁.cv.leviMap, ← Category.assoc U₁.e.hom, U₁.square, ← U₁.face.comp]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- The discrepancy of the two differentials is the same central
translation throughout every orbit of the smaller Levi. -/
theorem difference (q : D₀.Classes) (a₀ : rationalPoints D₀.lower.group) :
    rationalPoints.map N.small a₀ • N.vector q -
      Lie.targetMapLieHom (U₁.cv.πD ≫ U₁.cv.d) F (Lie.targetMapLieHom U₁.cv.iR F
        (U₁.embed (J.projection.pr (a₀ • D₀.representative q)))) =
    Lie.targetMapLinear N.small F J.Z₀ := by
  have hmem := (J.refinement i).stable a₀ _ ((J.refinement i).reps.mem q)
  have h := J.projection.right (a₀ • D₀.representative q) hmem
  change Lie.targetMapLinear D₀.shift.small.f F (J.projection.pr (a₀ • D₀.representative q)) +
    J.Z₀ = a₀ • D₀.representative q at h
  change rationalPoints.map N.small a₀ • Lie.targetMapLieHom N.small F (D₀.representative q) - _ = _
  rw [LeviDescentActual.smul_targetMapLieHom]
  let z := J.projection.pr (a₀ • D₀.representative q)
  change Lie.targetMapLinear N.small F (a₀ • D₀.representative q) -
    Lie.targetMapLinear (U₁.cv.πD ≫ U₁.cv.d) F (Lie.targetMapLinear U₁.cv.iR F
      (Lie.targetMapLinear U₁.e.hom F z)) = _
  have he := congrArg (fun k => Lie.targetMapLinear k F z) U₁.comp
  simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply] at he
  rw [he, sub_eq_iff_eq_add', ← map_add]
  exact congrArg (Lie.targetMapLinear N.small F) h.symm

/-- The embedded common vectors use the same index at every twist. -/
def representatives
    (ht : ∀ c, RegularTorus (Lie.targetMapLieHom U₁.cv.iR F (U₁.embed (J.point c)))) :
    U₁.cv.Representatives where
  I := J.Index
  finite := J.finite_index
  point c := U₁.embed (J.point c)
  toral c := ⟨⟨_, rfl⟩, (ht c).2⟩
  regular c := (ht c).1

variable (ht : ∀ c, RegularTorus (Lie.targetMapLieHom U₁.cv.iR F (U₁.embed (J.point c))))
  (ω : P.R.G →* ℂˣ) (κ : D₀.Twists → ℂˣ)

def alignment : Alignment (U₁.representatives J ht) (Q := P) (J := fun _ : D₀.Twists => D₀.Classes) where
  ω := ω
  R := J.refinement
  levi := J.levi
  index _ := Equiv.refl _
  incl _ := U₁.embed
  point _ _ := rfl
  κ := κ

theorem lifts (hc : ∀ z : Space N.point.D, ⁅Lie.targetMapLinear N.small F J.Z₀, z⁆ = 0)
    (q : D₀.Classes) :
    Lifts (U₁.alignment J ht ω κ) i q (rationalPoints.map N.small) (N.vector q) := by
  intro a₀ z
  exact (congrArg (fun y : Space N.point.D => ⁅y, z⁆) (U₁.difference J q a₀)).trans (hc z)

end CoverMap
end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
