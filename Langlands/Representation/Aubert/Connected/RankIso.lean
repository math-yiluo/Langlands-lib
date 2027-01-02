import Langlands.Representation.Aubert.Connected.Rank
import Langlands.Representation.Aubert.Connected.FiniteParabolic
import Langlands.Representation.Aubert.General.RationalRankGluing
import Mathlib.CategoryTheory.HomCongr

/-! # Restriction and gluing of isomorphisms between functors preserving support size -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

variable (F E : Finite.Reps.{u,v} hG ⥤ Finite.Reps.{u,v} hG) [F.Additive] [E.Additive]
  (f e : ∀ t, Rank.{u,v} hG i ν hi hν t ⥤ Rank.{u,v} hG i ν hi hν t)
  (hf : ∀ t, f t ⋙ rationalRankInclusion hG i ν hi hν t ≅ rationalRankInclusion hG i ν hi hν t ⋙ F)
  (he : ∀ t, e t ⋙ rationalRankInclusion hG i ν hi hν t ≅ rationalRankInclusion hG i ν hi hν t ⋙ E)

/-- A comparison of rank endofunctors gives one on the included rank, and conversely. -/
private def includeIso (t : ℕ) : (f t ≅ e t) ≃
    (rationalRankInclusion hG i ν hi hν t ⋙ F ≅ rationalRankInclusion hG i ν hi hν t ⋙ E) :=
  let j := rationalRankInclusion.{u,v} hG i ν hi hν t
  let hj := (Functor.FullyFaithful.ofFullyFaithful j).whiskeringRight _
  (hj.isoEquiv (X := f t) (Y := e t)).trans (Iso.isoCongr (hf t) (he t))

/-- Global natural isomorphisms are equivalent to families internal to the strata.
The inverse glues comparisons of the chosen rank endofunctors. -/
def rankIsoEquiv : (F ≅ E) ≃ (∀ t, f t ≅ e t) := by
  let j := rationalRankInclusion.{u,v} hG i ν hi hν
  let c := includeIso.{u,v} hG i ν hi hν F E f e hf he
  refine ⟨fun a t => (c t).symm (Functor.isoWhiskerLeft (j t) a),
    fun b => rationalGlueRankIsos hG i ν hi hν F E (fun t => c t (b t)), ?_, ?_⟩
  · intro a
    apply Iso.ext
    apply rationalRankNatTrans_ext hG i ν hi hν F E
    intro t
    exact congrArg Iso.hom ((rationalGlueRankIsos_restrict hG i ν hi hν F E
      (fun s => c s ((c s).symm (Functor.isoWhiskerLeft (j s) a))) t).trans
        ((c t).apply_symm_apply _))
  · intro b
    funext t
    exact (congrArg (c t).symm (rationalGlueRankIsos_restrict hG i ν hi hν F E
      (fun s => c s (b s)) t)).trans ((c t).symm_apply_apply _)

/-- After inclusion the glued isomorphism is the prescribed comparison transported
along the two specified restriction isomorphisms. -/
theorem rankIsoEquiv_glue (b : ∀ t, f t ≅ e t) (t : ℕ) :
    Functor.isoWhiskerLeft (rationalRankInclusion hG i ν hi hν t)
      ((rankIsoEquiv hG i ν hi hν F E f e hf he).symm b) =
      (hf t).symm ≪≫ Functor.isoWhiskerRight (b t) (rationalRankInclusion hG i ν hi hν t) ≪≫ he t :=
  rationalGlueRankIsos_restrict hG i ν hi hν F E
    (fun s => includeIso hG i ν hi hν F E f e hf he s (b s)) t

end Langlands.Aubert.General.RationalPointFamily.Connected
