import Langlands.Endoscopy.Weighted.CoverToralLift
import Langlands.Endoscopy.Weighted.CoverIntegral

/-! # Regularity of the refined representatives on a shifted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie Langlands.Endoscopy.Weighted.Unramified
open CentralizerArrangement.CoverCells.Heights.Measures
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w a s
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra centralizerFinite

namespace CentralizerCover
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : Type a} [Group A] {J : Type s} (R : SCRefinement.{a,u,s} A J)

/-- Coordinates for a refinement whose projection splits off a fixed
central summand in the connected centralizer. -/
structure ShiftedProjection (Cv : CentralizerCover L) where
  lower : R.R ≃* rationalPoints L.R
  embed : R.V ↪ Space L.R
  read : R.W ↪ Space Cv.leviSc
  equivariant : ∀ g v, embed (g • v) = lower g • embed v
  Z : Space L.R
  central : ∀ z : Space P.D, ⁅Lie.targetMapLinear (L.l ≫ L.p) F Z, z⁆ = 0
  lift : ∀ v ∈ R.C, Lie.targetMapLinear Cv.πR F (read (R.pr v)) + Z = embed v
  regular : ∀ x, RegularTorus (Lie.targetMapLieHom (L.l ≫ L.p) F (embed (R.X x)))

namespace ShiftedProjection
variable {R} (B₀ : ShiftedProjection R Cv)

def point (c : Σ x, R.orbit x) := B₀.read (scOrbitPoint R.π R.pr R.X c)

/-- Project an arbitrary rational translate. The lift lies in the same
central coset as the translate by the differential of the Levi square. -/
theorem translate (D : Cv.TorusModel) (x : J) (g : R.R) :
    RegularTorus (Lie.targetMapLieHom Cv.iR F (B₀.read (R.pr (g • R.X x)))) := by
  have : CharZero F := T.charZero
  obtain ⟨red⟩ := D.exists_reduction coverReduction_proof
  obtain ⟨p, hp⟩ := D.exists_projection coverLieProjection
  let v := g • R.X x
  have hv := B₀.lift v (R.stable g _ (R.reps.mem x))
  have he := congrArg (fun f => Lie.targetMapLinear f F (B₀.read (R.pr v))) Cv.leviMap
  simp only [Lie.targetMapLinear_comp Cv.πR (L.l ≫ L.p),
    Lie.targetMapLinear_comp Cv.iR (Cv.πD ≫ Cv.d), LinearMap.comp_apply] at he
  apply CoverDifferential.regular_lift Cv.isCover red hp
    (CoverDifferential.regular_translate (B₀.regular x) (rationalPoints.map (L.l ≫ L.p) (B₀.lower g)))
  intro z
  rw [LeviDescentActual.smul_targetMapLieHom, ← B₀.equivariant]
  apply Eq.trans _ (B₀.central z)
  apply congrArg (fun t : Space P.D => ⁅t, z⁆)
  change Lie.targetMapLinear (L.l ≫ L.p) F (B₀.embed v) -
    Lie.targetMapLinear (Cv.πD ≫ Cv.d) F (Lie.targetMapLinear Cv.iR F (B₀.read (R.pr v))) = _
  rw [← hv, map_add, he, add_sub_cancel_left]

theorem refined_regular (D : Cv.TorusModel) (c : Σ x, R.orbit x) :
    RegularTorus (Lie.targetMapLieHom Cv.iR F (B₀.point c)) := by
  unfold point scOrbitPoint
  rw [← R.equivariant]
  exact B₀.translate D c.1 _

/-- The covering representatives retain the transporter labels. -/
def representatives [Finite J] (D : Cv.TorusModel) : Cv.Representatives where
  I := Σ x, R.orbit x
  finite := inferInstanceAs (Finite (Σ x, R.orbit x))
  point := B₀.point
  toral c := ⟨⟨_, rfl⟩, (B₀.refined_regular D c).2⟩
  regular c := (B₀.refined_regular D c).1

end ShiftedProjection
end CentralizerCover
end Langlands.Endoscopy.Weighted
