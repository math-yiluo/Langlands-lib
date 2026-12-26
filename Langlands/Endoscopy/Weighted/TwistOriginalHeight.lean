import Langlands.Endoscopy.Weighted.CoverCells
import Langlands.Endoscopy.Weighted.LeviTorusHeight
import Langlands.Endoscopy.Weighted.CentralizerHeightReduction
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified

/-! # The original twisted height in a fixed root realization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Plancherel Langlands.AlgebraicGeometry.PointTopology
universe u v w w'
attribute [local instance] twistedHeightTopology

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} (T : TwistedLeviModel B U m)

namespace TwistedLeviModel
variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} (V : LeviTorus Rr m T.δ.hom T.leviAction)

/-- Construct the original Iwasawa heights from the ambient and Levi models,
independently of any twisted element or centralizer. -/
def originalHeight : TwistedHeightData B U M R (Rr.subtorusSpace V.f) := by
  have : Smooth G.X.hom := smooth_of_isReductive_model T.ambient T.redG
  have : ConnectedSpace G.X.left := connectedSpace_of_isReductive_model T.ambient T.redG
  exact V.heightData leviCocharacterIwasawa U T.ambient T.levi T.redG T.redM ⟨T.inclusion⟩
    T.level (by rw [← T.level]; exact T.levelM) T.twist

def originalWeight (g : rationalPoints G) : ℂ :=
  twistedWeight R (Rr.subtorusSpace V.f) ((T.originalHeight V).height g)

variable (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))

omit [IsAffineHom M.X.hom] in
/-- Agreement of the character pairings on cocharacters determines
the projected height on the entire Levi. -/
theorem leviHeight_eq (hθ : D.θ = T.leviAction) (hp : Rr.RealizesPairing V.f V.fM D.pair)
    (x : rationalPoints M) : D.leviHeight x = (T.originalHeight V).leviHeight x := by
  apply D.separates
  intro χ
  let ψ : fixedCharacters M T.leviAction := ⟨χ.val, fun b =>
    (congrArg (rationalCharacterEval χ.val) (DFunLike.congr_fun hθ b).symm).trans (χ.property b)⟩
  have he (y : E) (hy : y ∈ Rr.subtorusSpace V.f) : D.pair χ ⟨y, hy⟩ = V.pair ψ ⟨y, hy⟩ := by
    change y ∈ Submodule.span ℝ (Set.range fun ν : cocharacterLattice V.torus =>
      Rr.vector (ν ≫ V.f)) at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨ν, rfl⟩ := hz
      exact (hp χ ν).trans (V.realizesPairing ψ ν).symm
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add y z hy hz ey ez =>
      change D.pair χ (⟨y, hy⟩ + ⟨z, hz⟩) = V.pair ψ (⟨y, hy⟩ + ⟨z, hz⟩)
      rw [map_add, map_add, ey, ez]
    | smul r y hy ey =>
      change D.pair χ (r • (⟨y, hy⟩ : Rr.subtorusSpace V.f)) = V.pair ψ (r • ⟨y, hy⟩)
      rw [map_smul, map_smul, ey]
  rw [TwistedHeightData.leviHeight, D.evaluate, he _ ((T.originalHeight V).leviHeight x).property]
  exact (V.pair_project ψ _).symm

theorem height_eq (hem : D.embedM = rationalPoints.map m) (hθ : D.θ = T.leviAction)
    (hp : Rr.RealizesPairing V.f V.fM D.pair) (hu : Rr.RealizesUnipotent V.f D.N)
    (g : rationalPoints G) : D.height g = (T.originalHeight V).height g := by
  have : Smooth G.X.hom := smooth_of_isReductive_model T.ambient T.redG
  have : ConnectedSpace G.X.left := connectedSpace_of_isReductive_model T.ambient T.redG
  funext S
  by_cases hS : S ∈ parabolics R (Rr.subtorusSpace V.f)
  · obtain ⟨ν, hν, hpos, hN⟩ := Rr.exists_chamberUnipotent_eq V.f hS
    have hn : D.N S = (T.originalHeight V).N S := by
      change D.N S = Rr.chamberUnipotent V.f S
      rw [hN, ← hpos, hu ν hν]
    obtain ⟨x, u, hu', k, hk, rfl⟩ := D.factor S hS g
    have hu'' : u ∈ (T.originalHeight V).N S := hn ▸ hu'
    have hm : D.embedM = (T.originalHeight V).embedM := hem
    rw [D.height_eq hS hu' x hk, hm, (T.originalHeight V).height_eq hS hu'' x hk]
    exact T.leviHeight_eq V D hθ hp x
  · simp only [TwistedHeightData.height, dite_eq_right hS]

end TwistedLeviModel

namespace CentralizerArrangement.CoverCells
variable {T} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} (Z : A.CoverCells D)

/-- The weight on the original group agrees with the twisted side of
any actual descent height system in these root coordinates. -/
theorem originalWeight_eq (g : rationalPoints G) : T.originalWeight A.V' g =
    twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (Z.CH.twisted.height g) := by
  obtain ⟨_, _, he, hθ, hp, hu, _⟩ := Z.actual
  rw [TwistedLeviModel.originalWeight, T.height_eq A.V' Z.CH.twisted he hθ hp hu]

end CentralizerArrangement.CoverCells
end Langlands.Endoscopy.Weighted
