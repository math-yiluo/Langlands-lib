import Langlands.AlgebraicGeometry.Morphisms.FppfLocalAtTarget
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityCover
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact

/-! # Representing a sheaf with affine fppf models on a covering sieve -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.DescentModel

variable {B : Scheme.{u}} {F : Presheaf B} {R : Sieve B}

structure Model (F : Presheaf B) where
  X : Over B
  iso : (schemeYoneda B).obj X ≅ F
  affine : IsAffineHom X.hom
  flat : Flat X.hom
  lfp : LocallyOfFinitePresentation X.hom
  surj : Surjective X.hom

def restrict {U V : Scheme.{u}} (p : U ⟶ B) (q : V ⟶ U)
    (N : Model ((Over.map (q ≫ p)).op ⋙ F)) :
    Model ((Over.map q).op ⋙ (Over.map p).op ⋙ F) :=
  { N with iso := N.iso ≪≫ Functor.isoWhiskerRight (NatIso.op (Over.mapComp q p)).symm F ≪≫
      Functor.associator (Over.map q).op (Over.map p).op F }

lemma property (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hR : R ∈ Scheme.fppfTopology B) (X : Over B) (e : (schemeYoneda B).obj X ≅ F)
    (N : ∀ {U : Scheme.{u}} (q : U ⟶ B), R q → Model ((Over.map q).op ⋙ F))
    (h : ∀ {U : Scheme.{u}} (q : U ⟶ B) (hq : R q), P (N q hq).X.hom) : P X.hom := by
  apply Langlands.AlgebraicGeometry.FppfLocal.of_fppfTopology_sieve P X.hom R hR
  intro U q hq
  refine ⟨_, _, _, IsPullback.of_hasPullback X.hom q, ?_⟩
  let d := LocalRepresentation.localRepresentativeIso q X e (N q hq).X (N q hq).iso
  change P ((Over.pullback q).obj X).hom
  rw [← Over.w d.hom, P.cancel_left_of_respectsIso]
  exact h q hq

lemma affineBase [IsAffine B] (hF : Presheaf.IsSheaf (fppfTopology B) F)
    (hR : R ∈ Scheme.fppfTopology B)
    (N : ∀ {U : Scheme.{u}} (q : U ⟶ B), R q → Model ((Over.map q).op ⋙ F)) :
    ∃ X : Over B, Nonempty ((schemeYoneda B).obj X ≅ F) := by
  have : Precoverage.HasIsos Scheme.fppfPrecoverage.{u} :=
    ⟨fun f _ => f.singleton_mem_fppfPrecoverage⟩
  have : Precoverage.HasPullbacks Scheme.fppfPrecoverage.{u} :=
    inferInstanceAs (Precoverage.HasPullbacks
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  obtain ⟨A, hA, le⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hR
  obtain ⟨𝒰, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hA
  let P : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation
  let V : Scheme.Cover.{u} (Scheme.precoverage P) B :=
    (show Scheme.Cover (Scheme.precoverage P) B from 𝒰).ulift
  have : P.RespectsLeft @IsOpenImmersion := by dsimp [P]; infer_instance
  have : QuasiCompactCover V.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap fun i => by
      have : Flat (V.f i) := (V.map_prop i).1
      have : LocallyOfFinitePresentation (V.f i) := (V.map_prop i).2
      exact (V.f i).isOpenMap
  obtain ⟨W, a, hfin, _⟩ := QuasiCompactCover.exists_hom.{u} V
  have hr (j : W.I₀) : R (W.f j) := by
    change R (W.cover.f j)
    rw [← a.w₀ j]
    exact R.downward_closed (le _ (V.f (a.s₀ j)) (.mk _)) _
  have (j : W.I₀) : Flat (W.f j) := (W.map_prop j).1
  have (j : W.I₀) : LocallyOfFinitePresentation (W.f j) := (W.map_prop j).2
  obtain ⟨X, _, e⟩ := exists_quasiAffine_representation_of_finite_cover hF
    (fun j => Spec (W.X j)) W.f W.cover.exists_eq (fun j => (N _ (hr j)).X)
    (fun j => (N _ (hr j)).iso) (fun j => by
      have := (N _ (hr j)).affine
      have := isAffine_of_isAffineHom (N _ (hr j)).X.hom
      infer_instance)
  exact ⟨X, e⟩

theorem exists_representation (hF : Presheaf.IsSheaf (fppfTopology B) F)
    (hR : R ∈ Scheme.fppfTopology B)
    (N : ∀ {U : Scheme.{u}} (q : U ⟶ B), R q → Model ((Over.map q).op ⋙ F)) :
    ∃ X : Over B, Nonempty (F.RepresentableBy X) ∧ Flat X.hom ∧
      LocallyOfFinitePresentation X.hom ∧ Surjective X.hom := by
  have hm (i : B.affineCover.I₀) := affineBase
    (((Scheme.fppfTopology.overMapPullback (Type (u + 1)) (B.affineCover.f i)).obj
      ⟨F, hF⟩).property) (Scheme.fppfTopology.pullback_stable (B.affineCover.f i) hR)
    (fun q hq => restrict (B.affineCover.f i) q (N _ hq))
  choose H e using hm
  obtain ⟨X, ⟨d⟩⟩ := LocalRepresentation.exists_representation hF B.affineCover H
    (fun i => Classical.choice (e i))
  exact ⟨X, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm d⟩,
    property @Flat hR X d N (fun q hq => (N q hq).flat),
    property @LocallyOfFinitePresentation hR X d N (fun q hq => (N q hq).lfp),
    property @Surjective hR X d N (fun q hq => (N q hq).surj)⟩

end Langlands.GroupScheme.FppfTorsor.DescentModel
