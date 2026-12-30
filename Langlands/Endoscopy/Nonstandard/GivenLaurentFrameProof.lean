import Langlands.Endoscopy.Nonstandard.GivenLaurentFamilies
import Langlands.Endoscopy.Nonstandard.LaurentModelProof
import Langlands.Endoscopy.Weighted.LocalFaceModelExistenceProof
import Langlands.GroupScheme.IntegralModel.OrderedCellLemmas
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Rational.EndpointReductions

/-! # Transferring a pinned frame across the face at zero -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme StarActionFiniteStage
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type} [Group Γ] [Finite Γ]
    {D' : BasedDatum.{0,0,0}} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D'.datum.Aut} {S : Set D'.I} (C C' : LocalLevi π ρ S)

local notation "η₀" => Spec.algebraMap 𝒪[F] F
local notation "u₀" => algebraBaseMap F (SeparableClosure F)
local notation "b₀" => (u₀ ≫ η₀)

private theorem zeroFace (p : ℕ) [Fact p.Prime] [CharP F p]
    (h : C.Integral) (h' : C'.Integral) :
    Nonempty (C.FaceModel C' 0 (LinearEquiv.refl ℤ D'.X)) := by
  have hz (i : D'.I) : i ∈ (C.direction 0).zeros := by
    change (C.direction 0).z (D'.datum.root i) = 0
    rw [C.direction_apply, map_zero, map_zero]
  let r : D'.I ≃ ↥(C.direction 0).zeros :=
    ⟨fun i => ⟨i, hz i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact localFaceModelStatement_holds π p C C' h h' 0 (LinearEquiv.refl ℤ D'.X) r
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem zeroFaceIso (A : C.FaceModel C' 0 (LinearEquiv.refl ℤ D'.X)) :
    IsIso A.model.hom := by
  have hr := A.rep
  rw [LocalLevi.torusMap, groupHom_zero_comp_eq_trivialCocharacter,
    Dynamic.centralizer_trivialCocharacter] at hr
  have : IsIso A.j := by rw [← hr.topIso_hom]; infer_instance
  have hg : (GroupScheme.baseChange η₀).map A.model.hom =
      C'.B.genericIso.hom ≫ A.j ≫ C.B.genericIso.inv := by
    apply (cancel_mono C.B.genericIso.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using A.model.generic_comm
  have hK : IsIso ((Over.pullback η₀).map A.model.hom.hom.hom) := by
    change IsIso ((GroupScheme.baseChange η₀).map A.model.hom).hom.hom
    rw [hg]
    infer_instance
  have : Smooth C.B.group.X.hom := C.smooth
  have : IsClosedImmersion A.model.hom.hom.hom.left := A.closed
  have : IsIso A.model.hom.hom.hom :=
    isIso_of_isClosedImmersion_of_isIso_pullback A.model.hom.hom.hom hK
  let e : C'.B.group ≅ C.B.group := Grp.mkIso' (asIso A.model.hom.hom.hom)
  change IsIso e.hom
  infer_instance

private theorem transferFrame {k : Type} [Field k] [Algebra k ↥𝒪[F]]
    {D : BasedDatum.{0,0,0}} {σ : Γ →* D.datum.Aut}
    {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}
    {q : P.F.obj (op (Over.mk b₀))} (r : D.X → D'.X)
    (A : C.FaceModel C' 0 (LinearEquiv.refl ℤ D'.X))
    (fr : PinnedFrame k σ q C'.B C'.P.torus (C'.P.inclusion ≫ C'.i)
      (fun x => C'.L.weight (r x))) :
    Nonempty (PinnedFrame k σ q C.B C.P.torus (C.P.inclusion ≫ C.i)
      (fun x => C.L.weight (r x))) := by
  have := zeroFaceIso C C' A
  let m := fr.model ≪≫ asIso A.model.hom
  let t := fr.t ≪≫ (CommGroupScheme.baseChange u₀).mapIso A.iso.symm
  have he : (pinnedGenericIso q C.B fr.B m).hom =
      (pinnedGenericIso q C'.B fr.B fr.model).hom ≫ (GroupScheme.baseChange u₀).map A.j := by
    have hs := congrArg ((GroupScheme.baseChange u₀).map) A.model.generic_comm
    simp only [Functor.map_comp] at hs
    have ht := baseChange_map_eq_groupTowerIsoOf η₀ u₀ b₀ rfl A.model.hom
    simp only [pinnedGenericIso, m, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      Functor.map_comp, Category.assoc, ← hs, ht, Iso.hom_inv_id_assoc]
  refine ⟨{ H := fr.H, affine := fr.affine, pin := fr.pin, e := fr.e, based := fr.based,
            β := fr.β, action := fr.action, B := fr.B, model := m, t := t,
            inclusion := ?_, weight := ?_ }⟩
  · have hg {T U V : CommGroupScheme (Spec (CommRingCat.of F))} (x : T ⟶ U) (y : U ⟶ V) :
        CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom y =
          CommGroupScheme.groupHom (x ≫ y) := rfl
    have hc : C'.P.inclusion ≫ C'.i ≫ A.j =
        CommGroupScheme.groupHom A.iso.inv ≫ C.P.inclusion ≫ C.i := by
      rw [← A.comp, ← Category.assoc (CommGroupScheme.groupHom A.iso.inv), hg, A.iso.inv_hom_id]
      exact (Category.id_comp _).symm
    have hcomp := congrArg ((GroupScheme.baseChange u₀).map) hc
    simp only [Functor.map_comp] at hcomp
    have hinc := fr.inclusion
    simp only [Functor.map_comp] at hinc
    simp only [he, ← Category.assoc _ (pinnedGenericIso q C'.B fr.B fr.model).hom, hinc]
    have hgroup : CommGroupScheme.groupHom t.hom = CommGroupScheme.groupHom fr.t.hom ≫
        (GroupScheme.baseChange u₀).map (CommGroupScheme.groupHom A.iso.inv) := rfl
    simp only [Category.assoc, hcomp, hgroup, Functor.map_comp]
  · intro x
    have hw := fr.weight x
    change C'.L.weight (r x) = _ at hw
    change C.L.weight (r x) =
      ((CommGroupScheme.baseChange u₀).map A.iso.hom ≫ fr.t.inv) ≫ _
    rw [Category.assoc, ← hw]
    exact (A.weight (r x)).symm

end

/-- Use the zero cocharacter to identify the integral ambient groups over
one diagram and carry the pinned twist to the prescribed family. -/
theorem givenLaurentFrame : GivenLaurentFrameStatement := by
  intro F _ _ _ _ k _ _ D Γ _ _ σ h hσ π V _ _ _ e U p _ _ hp hU P q hq
  obtain ⟨R, C, Y⟩ := U
  obtain ⟨⟨R', C', Y'⟩, hR, hu, -, ⟨fr⟩⟩ := laurentModel k σ h hσ π e R p hp P q hq
  change R' = R at hR
  subst R'
  obtain ⟨A⟩ := zeroFace (C (full h)) (C' (full h)) p
    (hU (full h)).1.pinning (hu (full h)).1.pinning
  exact transferFrame _ _ (R (full h)).restrict.e.symm A fr

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
