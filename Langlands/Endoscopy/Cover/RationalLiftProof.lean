import Langlands.Endoscopy.Cover.RationalLift
import Langlands.Endoscopy.Cover.MaximalTorusProof
import Langlands.Endoscopy.Cover.QuasiSplitProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof

/-! # Rational maximal torus lift and restriction of a character -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality GroupTheory
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u v r l

/-- The one-step pushout by the restricted character gives the cartesian lift. -/
theorem directPushouts {K A S B E G : Type*} [CommGroup K] [Group A] [Group S] [CommGroup B]
    [Group E] [Group G] [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace S]
    [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup E]
    [CompactSpace K] [CompactSpace B] [T2Space A] [T2Space S] [T2Space B] [T2Space E]
    [LocallyCompactSpace A] [LocallyCompactSpace E]
    (D : GroupExtension K A S) (hc : D.inl.range ≤ Subgroup.center A)
    (M : GroupExtension B E G) (p : K →ₜ* B) (d : S →* G)
    (he : M.inl.range ≤ Subgroup.center E)
    (hD : TopologicalGroup.IsSES D.inl D.rightHom) (hM : TopologicalGroup.IsSES M.inl M.rightHom) :
    DirectPushouts.{l} D hc M p d := by
  refine ⟨he,?_⟩
  intro g hg C _ _ _ _ _ x
  obtain ⟨_,_,_,_,_,hi,hi',_⟩ := compactPushoutAt.{_,_,_,_,0} _ _ _ _ D hc hD p
  obtain ⟨hXt,hXh,_,hXc,hX,hj,hj',_⟩ := compactPushoutAt.{_,_,_,_,0} _ _ _ _ M he hM x
  let i := changeKernelMap D hc p
  let j := changeKernelMap M he x
  let y : A →ₜ* CentralPushout M he (kernelToCenter x) :=
    ⟨j.comp (g.toMonoidHom.comp i), hj.comp (g.continuous.comp hi)⟩
  apply coverSquare _ _ _ _ _ _ D (changeKernel M he x) hc hXc hD hX (x.comp p) d y
  refine ⟨?_,fun a => hg.2 (i a)⟩
  intro k
  exact (congrArg j ((congrArg g (hi' k)).trans (hg.1 (p k)))).trans (hj' (p k))

private theorem pointTopology (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) : IsTopologicalGroup (TorusPoints F T) ∧
      T2Space (TorusPoints F T) ∧ LocallyCompactSpace (TorusPoints F T) := by
  let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  let : IsTopologicalRing (CommAlgCat.of F F) := inferInstanceAs (IsTopologicalRing F)
  let : T2Space (CommAlgCat.of F F) := inferInstanceAs (T2Space F)
  let : LocallyCompactSpace (CommAlgCat.of F F) := inferInstanceAs (LocallyCompactSpace F)
  have hr := hT.isConnectedReductive_of_fieldSplitting
  have := hr.smooth
  have := hr.isAffineHom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  exact ⟨GroupScheme.affinePointsIsTopologicalGroup T.toGrp (CommAlgCat.of F F),
    GroupScheme.affinePointsT2Space T.toGrp (CommAlgCat.of F F),
    GroupScheme.affinePointsLocallyCompactSpace T.toGrp (CommAlgCat.of F F)⟩

private theorem split_direct {Γ N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup N]
    {τ : Representation ℤ Γ N} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {S B E G U : Type*} [CommGroup S] [CommGroup B] [Group E] [Group G] [Group U]
    [TopologicalSpace S] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace G]
    [TopologicalSpace U] [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S]
    [IsTopologicalGroup B] [T2Space B] [CompactSpace B]
    (I : TorusInput τ q S) (M : GroupExtension B E G) (p : PontryaginDual (TwoCocycle τ) →ₜ* B)
    (d : S →* G) {i : U →* E} {a : U →* G} (hsm : IsSplitCentralCover M i a) :
    DirectPushouts.{l} I.row I.central M p d := by
  obtain ⟨hXt,hXh,hXl,hX,_,_,hXc,_⟩ := hsm
  obtain ⟨hIl,hI,_⟩ := dualPullbackExact _ _ S (negativeDifferential τ q)
    (unitaryCorrespondence τ q I.llc I.ordinary) I.lifting
  exact directPushouts I.row I.central M p d hXc hI hX

set_option maxHeartbeats 1200000 in
private theorem kernel_identification (F K : Type u) [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    (h : IsConnectedReductive G) (b : Choice F G) :
    (pseudoFundamentalMap F K b.torus.toGrp G b.isMaximal.1.isConnectedReductive_of_fieldSplitting
      h b.inclusion).comp (torusKernelMap F K b.torus b.isMaximal.1) =
      torusKernelHom (latticeProjection F K G h b) := by
    apply DFunLike.ext
    intro k
    apply PontryaginDual.ext
    intro z
    apply congrArg k
    apply (TwoCocycle.rep (torusAction F K b.torus)).injective
    apply Subtype.ext
    funext δ
    apply MonoidHom.ext
    intro n
    have hm := (torusFundamental F K b.torus b.isMaximal.1).2.2 G h b (𝟙 b.torus) n.toAdd
    rw [show CommGroupScheme.groupHom (𝟙 b.torus) = 𝟙 b.torus.toGrp from rfl,
      Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at hm
    exact congrArg (fun m => TwoCocycle.eval (fundamentalGroupGalois F G K h) z δ
      (Multiplicative.ofAdd m)) hm

set_option maxHeartbeats 2400000 in
/-- Use the lift from the ordinary diagram with the splitting from the
    quasi-split construction and identify the map on kernels. -/
theorem rationalLift : RationalLiftStatement.{u,v,r,l} := by
  intro F K _ _ _ _ _ _ _ _ G hG a b h hb
  refine ⟨kernel_identification F K G h b,?_⟩
  intro H _ _ _ _ _ P e hP W _ _ _ q R hR L J V I f c p d t hn D
  obtain ⟨σ,hsp,hσ,hboth⟩ := (quasiSplit F K G hG a).2 H P e hP W q L.llc J.llc
    L.ordinary L.lifting J.ordinary hn
  let hc := hboth.2.choose
  have hsm := hboth.2.choose_spec.2.2
  refine Exists.intro σ (And.intro hsp (Exists.intro hσ ?_))
  intro E z
  refine And.intro hboth (Exists.intro hc ?_)
  have htopT := pointTopology F a.torus a.isMaximal.1
  have := htopT.1
  have := htopT.2.1
  have := htopT.2.2
  have htopR := pointTopology F R hR
  have := htopR.1
  have := htopR.2.1
  have := htopR.2.2
  have htopS := pointTopology F b.torus b.isMaximal.1
  have := htopS.1
  have := htopS.2.1
  have := htopS.2.2
  refine ⟨maximalTorus P d f c p L J V I D σ hσ (latticeProjection_sc F K G h a) hc
    hP.2.1 hP.2.2.1 hP.2.2.2.1 hsp.1 hsp.2.2,?_⟩
  exact split_direct I (changeKernel (P.extension (L.fullRow f) σ hσ) hc
    (barToPseudo F K G h a)) (torusKernelHom p) d hsm

end Langlands.Endoscopy.Cover
