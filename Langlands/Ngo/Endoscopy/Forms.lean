import Langlands.Ngo.Endoscopy.Data
import Langlands.Ngo.Endoscopy.Form
import Langlands.GroupScheme.SubgroupFunctor.EtaleLocality

/-! The ambient and endoscopic groups over the same base. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard GroupScheme EtaleRightTorsor
open Langlands.AlgebraicGeometry.FiniteEtale

universe u v

variable {X X' : Scheme.{u}}

namespace TwistedGroup

variable {J : Type v} [Group J] {ρ : EtaleRightTorsor X J} {Y : GroupScheme X}
  {a : J →* Aut Y}

/-- Equality on framed tests detects equality, even on tests without a global frame. -/
theorem hom_ext_frames (ρ : EtaleRightTorsor X J) {T V : Over X} {x y : T ⟶ V}
    (h : ∀ {S : Over X}, ρ.F.obj (op S) → ∀ f : S ⟶ T, f ≫ x = f ≫ y) : x = y := by
  obtain ⟨𝒰,h𝒰⟩ := (ρ.pullback T.hom).locally_nonempty
  let : EffectiveEpiFamily 𝒰.X 𝒰.f := SubgroupFunctor.effectiveEpiFamily_etaleCover 𝒰
  apply Over.OverMorphism.ext
  apply EffectiveEpiFamily.hom_ext 𝒰.X 𝒰.f
  intro i
  exact congrArg (fun m => m.left) (h (S := (Over.map T.hom).obj (Over.mk (𝒰.f i)))
    (h𝒰 i).some (Over.homMk (𝒰.f i) rfl))

variable (M : TwistMapStatement.{u,v}) (B C : TwistedGroup ρ a)

/-- Comparison of twists preserving the frames as an isomorphism of group schemes. -/
def comparison : B.bundle ≅ C.bundle := by
  let i : B.bundle.X ≅ C.bundle.X := TwistedSpace.comparison M B.space C.space
  have hi {T : Over X} (e : ρ.F.obj (op T)) (x : T ⟶ Y.X) :
      B.chart e x ≫ i.hom = C.chart e x := TwistedSpace.comparison_apply M B.space C.space e x
  haveI : IsMonHom i.hom := Semidirect.isMonHom_of_mul_comp i.hom (by
    intro T x y
    apply hom_ext_frames ρ
    intro S e h
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    obtain ⟨x',hx⟩ := (B.chart e).surjective (h ≫ x)
    obtain ⟨y',hy⟩ := (B.chart e).surjective (h ≫ y)
    rw [← hx, ← hy, ← map_mul, hi, hi, hi, map_mul])
  exact Grp.mkIso' i

theorem comparison_apply {T : Over X} (e : ρ.F.obj (op T)) (x : T ⟶ Y.X) :
    B.chart e x ≫ (comparison M B C).hom.hom.hom = C.chart e x :=
  TwistedSpace.comparison_apply M B.space C.space e x

theorem comparison_unique (i : B.bundle ≅ C.bundle)
    (hi : ∀ {T : Over X} (e : ρ.F.obj (op T)) (x : T ⟶ Y.X),
      B.chart e x ≫ i.hom.hom.hom = C.chart e x) : i = comparison M B C := by
  apply Iso.ext
  apply Grp.hom_ext
  apply hom_ext_frames ρ
  intro S e f
  obtain ⟨x,rfl⟩ := (B.chart e).surjective f
  exact (hi e x).trans (comparison_apply M B C e x).symm

end TwistedGroup

variable {D : BasedDatum.{u,u,u}} {G : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)}
  {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

namespace TorsorDatum

/-- Both groups with specified pinned descent, from the same endoscopic reduction. -/
structure Forms (d : TorsorDatum D G) (f : X ⟶ Spec (.of k)) where
  outer : d.Associated
  ambient : PinnedForm D f G
  endoscopic : PinnedForm d.H f outer.Q

variable {d : TorsorDatum D G}

namespace Forms

variable (F : d.Forms f)

/-- Ambient group charts in the common reduction. -/
def overG := F.ambient.restrict d.overG

/-- Endoscopic group charts in the common reduction. -/
def overH := F.endoscopic.restrict F.outer.overH

/-- Both groups pull back along the same base map. -/
def pullback (g : X' ⟶ X) : (d.pullback g).Forms (g ≫ f) where
  outer := F.outer.pullback d g
  ambient := PinnedForm.pullback F.ambient g
  endoscopic := PinnedForm.pullback F.endoscopic g

theorem quasiSplit (P : PinnedFormStatement.{u}) :
    IsRelativeQuasiSplit F.ambient.bundle ∧ IsRelativeQuasiSplit F.endoscopic.bundle :=
  ⟨P D f G F.ambient, P d.H f F.outer.Q F.endoscopic⟩

/-- Comparison even when the two associated outer torsors were chosen independently. -/
def compareH (M : TwistMapStatement.{u,u}) (F' : d.Forms f) :
    F.endoscopic.bundle ≅ F'.endoscopic.bundle :=
  TwistedGroup.comparison M F.overH F'.overH

theorem compareH_apply (M : TwistMapStatement.{u,u}) (F' : d.Forms f) {T : Over X}
    (e : d.P.F.obj (op T)) (x : T ⟶ ((GroupScheme.baseChange f).obj (splitGroup d.H k)).X) :
    F.overH.chart e x ≫ (F.compareH M F').hom.hom.hom = F'.overH.chart e x :=
  TwistedGroup.comparison_apply M F.overH F'.overH e x

variable {T : Over X} (e : d.P.F.obj (op T))

/-- Trivialize the ambient group in a frame of the reduction. -/
def splitG : (GroupScheme.baseChange (T.hom ≫ f)).obj (splitGroup D k) ≅
    (GroupScheme.baseChange T.hom).obj F.ambient.bundle :=
  baseChangeCompIso f T.hom _ ≪≫ F.overG.chartIso e

/-- Trivialize the endoscopic group in the same frame. -/
def splitH : (GroupScheme.baseChange (T.hom ≫ f)).obj (splitGroup d.H k) ≅
    (GroupScheme.baseChange T.hom).obj F.endoscopic.bundle :=
  baseChangeCompIso f T.hom _ ≪≫ F.overH.chartIso e

end Forms

/-- Construction over any given ambient form of the required outer type. -/
def forms (d : TorsorDatum D G) (B : PinnedForm D f G)
    (I : InductionStatement.{u,u}) (A : AffineTwistStatement.{u,u}) (M : TwistMapStatement.{u,u})
    (H : GroupTwistStatement.{u,u}) : d.Forms f where
  outer := d.associated I
  ambient := B
  endoscopic := (PinnedForm.exists_of_descent A M H d.H f (d.associated I).Q).choose

end TorsorDatum

namespace PointedDatum.Realization

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X}
  {ρG : endoscopicPiOne x →* basedAutomorphisms D.datum D.base}
  {d : SchemePointedDatum x D ρG} {q : G.Frame x} (r : d.Realization q)

/-- The two forms split together over a finite étale cover carrying the given frame. -/
theorem common_cover [ConnectedSpace X] (F : r.torsor.Forms f) :
    ∃ (Y : Cover X) (y : Fiber x Y) (e : r.P.F.obj (op Y.obj)),
      Surjective Y.obj.hom ∧ r.P.F.map y.op e = r.p ∧
      Nonempty ((GroupScheme.baseChange (Y.obj.hom ≫ f)).obj (splitGroup D k) ≅
        (GroupScheme.baseChange Y.obj.hom).obj F.ambient.bundle) ∧
      Nonempty ((GroupScheme.baseChange (Y.obj.hom ≫ f)).obj (splitGroup d.H k) ≅
        (GroupScheme.baseChange Y.obj.hom).obj F.endoscopic.bundle) := by
  obtain ⟨Y,y,e,he,_⟩ := r.monodromy.2
  have hc : IsClopen (Set.range Y.obj.hom) :=
    ⟨Y.obj.hom.isClosedMap.isClosed_range, Y.obj.hom.isOpenMap.isOpen_range⟩
  have hs : Surjective Y.obj.hom :=
    ⟨Set.range_eq_univ.mp (hc.eq_univ ⟨_, y.left (IsLocalRing.closedPoint Ω), rfl⟩)⟩
  exact ⟨Y,y,e,hs,he,⟨F.splitG e⟩,⟨F.splitH e⟩⟩

end PointedDatum.Realization

end Langlands.Ngo
