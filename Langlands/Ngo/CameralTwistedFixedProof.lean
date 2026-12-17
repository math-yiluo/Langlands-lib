import Langlands.Ngo.CameralFixedLocal
import Langlands.Ngo.CameralFixedRepresentation
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descent of the twisted fixed Weil group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open Langlands.AlgebraicGeometry.AlgebraicSpace
universe u v w z

namespace Langlands.Ngo.Cameral.FixedSheaf

section Cover

variable {X : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor X D)

open Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart

/-- Over a compact base, one affine étale surjection suffices for a frame. -/
private theorem affine_frame [CompactSpace X] :
    ∃ V : Over X, IsAffine V.left ∧ Etale V.hom ∧ Surjective V.hom ∧ Nonempty (ρ.F.obj (op V)) := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let V := fun i => Over.mk (𝒰.f i)
  let Q := sigmaOver V
  have : Etale Q.hom := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) 𝒰.map_prop
  have : Surjective Q.hom := by
    change Surjective (Sigma.desc 𝒰.f)
    infer_instance
  have hZ : CategoryTheory.Presheaf.IsSheaf (Scheme.zariskiTopology.over X) ρ.F :=
    ρ.sheaf.of_le (fun _ _ h => Scheme.zariskiTopology_le_etaleTopology _ h)
  have hs : Presieve.IsSheafFor ρ.F (Presieve.ofArrows V (sigmaOverι V)) := by
    rw [Presieve.isSheafFor_iff_generate]
    apply (isSheaf_iff_isSheaf_of_type _ _).mp hZ
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (sigmaOpenCover (fun i => (V i).left)).mem_grothendieckTopology
  obtain ⟨y, _, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hs
    (fun i => (h𝒰 i).some) (by
      intro i j W b c hbc
      by_cases hij : i = j
      · subst j
        have : Mono (sigmaOverι V i) := Over.mono_of_mono_left _
        rw [(cancel_mono (sigmaOverι V i)).mp hbc]
      · have : IsEmpty W.left := isEmpty_of_commSq_sigmaι_of_ne
          (g := fun k => (V k).left)
          (show CommSq b.left c.left
            (Sigma.ι (fun k => (V k).left) i) (Sigma.ι (fun k => (V k).left) j) from
              ⟨congrArg (fun k => k.left) hbc⟩) hij
        have hu (e e' : ρ.F.obj (op W)) : e = e' := by
          obtain ⟨d, hd, _⟩ := ρ.simply_transitive e e'
          have : d = 1 := by ext x; exact isEmptyElim x
          rwa [this, ρ.act_one] at hd
        exact hu _ _)
  let R := Langlands.GroupScheme.Descent.affineEtaleRefinement Q.hom
  let W : Over X := Over.mk (R.map ≫ Q.hom)
  let b : W ⟶ Q := Over.homMk R.map
  exact ⟨W, R.affine, by change Etale (R.map ≫ Q.hom); infer_instance,
    R.surjective, ⟨ρ.F.map b.op y⟩⟩

end Cover

open Langlands.AlgebraicGeometry

/-- Descent of a smooth affine representative along an affine étale cover. -/
private theorem descend {B C : Scheme.{u}} [IsAffine B] [IsAffine C]
    (p : C ⟶ B) [Etale p] [Surjective p] {F : AlgebraicSpace.Presheaf B}
    (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology B) F) (M : Over C)
    (hM : IsAffine M.left) (sm : Smooth M.hom) (e : ((Over.map p).op ⋙ F).RepresentableBy M) :
    ∃ N : Over B, IsAffineHom N.hom ∧ Smooth N.hom ∧ Nonempty ((schemeYoneda B).obj N ≅ F) := by
  obtain ⟨Z, q, rfl⟩ := Over.mk_surjective M
  have : IsAffine Z := hM
  let N := FppfQuasiAffineRepresentabilityDescent.quasiAffineModel (π := p) (q' := q) e hF
  let d := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} F N.val) N.property.2.some
  let i := LocalRepresentation.localRepresentativeIso p N.val d (Over.mk q)
    ((Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _) e)
  have : IsAffine (pullback N.val.hom p) := IsAffine.of_isIso i.hom.left
  have : IsAffine N.val.left := FaithfullyFlatAffineDescent.isAffine_of_isPullback
    (IsPullback.of_hasPullback N.val.hom p)
  refine ⟨N.val, isAffineHom_of_isAffine _, ?_, ⟨d⟩⟩
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := N.val.hom) (g := p)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  change Smooth ((Over.pullback p).obj N.val).hom
  rw [← Over.w i.hom]
  exact (MorphismProperty.cancel_left_of_respectsIso (@Smooth) i.hom.left _).mpr sm

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut}
  (A : ToralTwist f ρ a) (M : FixedModel k P)

private theorem affine_pull {U V W : Scheme.{u}} (p : U ⟶ W) (g : V ⟶ W)
    (hp : IsAffineHom p) (hV : IsAffine V) : IsAffine (pullback p g) := inferInstance

include M in
private theorem affine_model {B : Scheme.{u}} [IsAffine B] (j : B ⟶ A.base.bundle.left) :
    ∃ N : Over B, IsAffineHom N.hom ∧ Smooth N.hom ∧
      Nonempty ((schemeYoneda B).obj N ≅ (Over.map j).op ⋙ functor A (.id ρ)) := by
  obtain ⟨V, hV, he, hs, ⟨s⟩⟩ := affine_frame ((ρ.pullback A.base.bundle.hom).pullback j)
  let W := (Over.map j).obj V
  let H := localGroup (A := A) (W := W) M s
  have : IsAffine M.group.toGrp.X.left := M.affine
  have hm : IsAffineHom M.group.toGrp.X.hom := isAffineHom_of_isAffine _
  have : Smooth M.group.toGrp.X.hom := M.smooth
  let l := FixedChart.param (A := A) s (par (A := A) W)
  have hH : IsAffine H.left := affine_pull M.group.toGrp.X.hom l hm hV
  have sH : Smooth H.hom := inferInstanceAs (Smooth (pullback.snd M.group.toGrp.X.hom l))
  let F := functor A (.id ρ)
  have hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology B) ((Over.map j).op ⋙ F) :=
    ((Scheme.fppfTopology.overMapPullback (Type (u + 1)) j).obj
      ⟨F, isSheaf A (.id ρ)⟩).property
  let i : (Over.map V.hom).op ⋙ (Over.map j).op ⋙ F ≅ (Over.map (V.hom ≫ j)).op ⋙ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.op (Over.mapComp V.hom j)) _
  exact descend V.hom hF H hH sH ((framed (A := A) (W := W) M s).ofIso i.symm)

include M in
private theorem model : ∃ N : Over A.base.bundle.left, IsAffineHom N.hom ∧ Smooth N.hom ∧
    Nonempty ((functor A (.id ρ)).RepresentableBy N) := by
  let C := A.base.bundle.left.affineCover
  choose H hH sH e using fun i => affine_model A M (C.f i)
  obtain ⟨N, ⟨d⟩⟩ := LocalRepresentation.exists_representation (isSheaf A (.id ρ)) C H
    (fun i => (e i).some)
  have hN := LocalRepresentation.property_of_local_representations (@IsAffineHom) N d C H
    (fun i => (e i).some) hH
  have sN := LocalRepresentation.property_of_local_representations (@Smooth) N d C H
    (fun i => (e i).some) sH
  exact ⟨N, hN, sN, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm d⟩⟩

include M in
private theorem exists_twistedFixed : Nonempty (TwistedFixed A) := by
  obtain ⟨N, ha, hs, ⟨r⟩⟩ := model A M
  let e {T : Over S} (c : T ⟶ A.base.bundle) : (Over.mk c.left ⟶ N) ≃ families A (.id ρ) c :=
    r.homEquiv.trans (equiv (.id ρ) c)
  refine ⟨mkTwistedFixed A N ha hs e ?_ ?_⟩
  · intro T U c b g h x
    exact (congrArg (equiv (.id ρ) b) (r.homEquiv_comp (overParameter g h) x)).trans
      (equiv_map g h _)
  · intro E _ Q θ δ T c
    exact reframe_bijective δ c

end Langlands.Ngo.Cameral.FixedSheaf

namespace Langlands.Ngo

/-- The twisted fixed Weil group and its evaluation in every auxiliary torsor. -/
theorem cameralTwistedFixed : CameralTwistedFixedStatement.{u,v,w,z} := by
  intro k _ X _ _ _ I _ Y _ _ _ P _ b hg S f D _ ρ a A
  exact Cameral.FixedSheaf.exists_twistedFixed A (Cameral.fixedModel hg)

#print axioms cameralTwistedFixed

end Langlands.Ngo
