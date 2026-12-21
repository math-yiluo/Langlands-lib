import Langlands.Ngo.Local.TwistedSpringerOrbit
import Langlands.Ngo.Local.SpringerOrbitFrames
import Langlands.GroupScheme.OrbitFrameTorsorProof

/-! # A trivialization of the twisted regular orbit -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.Ngo.Local

private theorem translate {L M N : Type (u+1)} [Group L] (e : L ≃ M)
    (i : M → N) (hi : Function.Injective i) (act : L → N → N)
    (hm : ∀ j l, i (e (j * l)) = act j (i (e l))) (z w : M) :
    ∃! j : L, act j (i z) = i w := by
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨y, rfl⟩ := e.surjective w
  refine ⟨y / x, by
    change act (y / x) (i (e x)) = i (e y)
    rw [← hm, div_mul_cancel], ?_⟩
  intro j hj
  rw [← hm] at hj
  exact mul_right_cancel ((e.injective (hi hj)).trans (div_mul_cancel y x).symm)

/-- Smoothness of the section orbit supplies the local frames needed for
reduction to the stabilizer. -/
theorem regularSpringerOrbit {S : Scheme.{u}} {G : GroupScheme S} {V C : Over S}
    {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
    (q : SectionSymmetry b χ ε U) (h : SmoothSectionOrbit b ε U)
    {R : CommRingCat.{u}} {r : Spec (CommRingCat.of (PowerSeries R)) ⟶ S}
    (a : Over.mk r ⟶ C) : RegularSpringerOrbit q a := by
  have := q.comm
  have := q.smooth
  have := q.smoothGroup
  have := q.separated
  have := q.separatedBase
  have : IsCommMonObj ((baseChange a.left).obj (ActionStabilizer.fibreGroup b ε)).X := by
    change IsCommMonObj ((Over.pullback a.left).obj (ActionStabilizer.fibreGroup b ε).X)
    infer_instance
  have : IsAffineHom ((baseChange a.left).obj (ActionStabilizer.fibreGroup b ε)).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ q.affine
  have : Smooth ((baseChange a.left).obj (ActionStabilizer.fibreGroup b ε)).X.hom := by
    change Smooth (Limits.pullback.snd (ActionStabilizer.fibreGroup b ε).X.hom a.left)
    infer_instance
  have : IsAffineHom ((baseChange r).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ q.affineGroup
  have : Smooth ((baseChange r).obj G).X.hom := by
    change Smooth (Limits.pullback.snd G.X.hom r)
    infer_instance
  have : IsSeparated ((Over.pullback r).obj C).hom := by
    change IsSeparated (Limits.pullback.snd C.hom r)
    infer_instance
  let Z := SpringerDatum.specialize b r (a ≫ ε) U
  have : IsSeparated Z.V.hom := by
    change IsSeparated (Limits.pullback.snd V.hom r)
    infer_instance
  let F := q.family a
  have hr : Z.ReferenceRegular := h.referenceRegular a
  let e : q.picard a ⋙ forget CommGrpCat ≅ Z.regularPart.toFunctor :=
    F.regularOrbitIso hr FppfTorsor.orbitFrameTorsor (q.stabilizer a)
      (h.localFrames a q.invariant q.section_comp)
  refine ⟨e, ?_⟩
  intro A
  have hm (j l : (q.picard a).obj A) : Z.regularInclusion.app A (e.hom.app A (j * l)) =
      ((q.action a).action A).smul j (Z.regularInclusion.app A (e.hom.app A l)) :=
    (congrArg (Z.regularInclusion.app A) (F.regularOrbit_mul hr j l)).trans
      (F.regularInclusion_smul j (e.hom.app A l))
  refine ⟨hm, ⟨e.hom.app A (1 : (q.picard a).obj A)⟩, ?_⟩
  have hi : Function.Injective (Z.regularInclusion.app A) := by
    intro x y hxy
    have hval := congrArg (fun z : Z.fibre.toFunctor.obj A => z.val) hxy
    exact Subtype.ext hval
  exact translate (L := (q.picard a).obj A) (e.app A).toEquiv (Z.regularInclusion.app A)
    hi ((q.action a).action A).smul hm

theorem twistedSpringerOrbit : TwistedSpringerOrbitStatement.{u,v,w,z} := by
  intro k _ G _ p hg X _ I _ Y _ P e S f D _ ρ α A β B V W U χ ε K R r a
  exact regularSpringerOrbit (SectionSymmetry.ofKostant K hg) (twistedRegularOrbit hg K).2.1 a

end Langlands.Ngo.Local
