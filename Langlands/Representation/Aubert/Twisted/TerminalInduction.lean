import Langlands.Representation.Aubert.Twisted.TerminalFunctor
import Langlands.Representation.Aubert.Twisted.InducedSupports

/-! # Opposite induction on the full group from comparison on one component -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace Langlands.Aubert.Twisted.IndexTwo

universe i g r s t
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G} {D : IndexTwo H}

namespace SupportModel
variable {A A' : SmoothRep.{0,g,r} ℂ G} {B B' : SmoothRep.{0,g,r} ℂ H}
    (M : D.SupportModel A.representation B.representation)
    (M' : D.SupportModel A'.representation B'.representation)

/-- The first inclusion as a morphism of smooth representations. -/
def inclusion : B ⟶ SmoothRep.restrictSubgroup H A := SmoothRep.ofHom M.inc

/-- The retraction to the model of the first support. -/
def projection : SmoothRep.restrictSubgroup H A ⟶ B := SmoothRep.ofHom M.res

private theorem ext {X Y : SmoothRep.{0,g,r} ℂ H} {f g : X ⟶ Y}
    (h : ∀ x : X, SmoothRep.hom f x = SmoothRep.hom g x) : f = g := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  exact DFunLike.ext _ _ h

private theorem eval_eq {X Y : SmoothRep.{0,g,r} ℂ H} {f g : X ⟶ Y}
    (h : f = g) (x : X) : SmoothRep.hom f x = SmoothRep.hom g x := by rw [h]

variable (F : SmoothRep.{0,g,r} ℂ H ⥤ SmoothRep.{0,g,s} ℂ H)
    {Y : SmoothRep.{0,g,s} ℂ G} (e : SmoothRep.restrictSubgroup H Y ≅ F.obj (SmoothRep.restrictSubgroup H A))
    (P : D.Support Y.representation)

/-- Projection to the first support as an endomorphism on the restriction. -/
def idempotent : SmoothRep.restrictSubgroup H A ⟶ SmoothRep.restrictSubgroup H A :=
  SmoothRep.ofHom ⟨M.proj.p, fun h => LinearMap.ext (M.proj.comm h)⟩

/-- Apply the connected functor to the inclusion and retraction. The comparison
of projections records which summand is identified with the first support. -/
def send (hp : ∀ x : SmoothRep.restrictSubgroup H Y, SmoothRep.hom (e.hom ≫ F.map
    (idempotent (A := A) (B := B) M) ≫ e.inv) x = P.p x) :
    D.SupportModel Y.representation (F.obj B).representation where
  proj := P
  inc := SmoothRep.hom (F.map (inclusion (A := A) (B := B) M) ≫ e.inv)
  res := SmoothRep.hom (e.hom ≫ F.map (projection (A := A) (B := B) M))
  retract := by
    have hm : (inclusion (A := A) (B := B) M) ≫ (projection (A := A) (B := B) M) = 𝟙 B := ext M.retract
    have h : (F.map (inclusion (A := A) (B := B) M) ≫ e.inv) ≫ (e.hom ≫ F.map (projection (A := A) (B := B) M)) = 𝟙 (F.obj B) := by
      rw [Category.assoc, e.inv_hom_id_assoc, ← F.map_comp, hm, F.map_id]
    exact eval_eq h
  composite := by
    have hm : (projection (A := A) (B := B) M) ≫ (inclusion (A := A) (B := B) M) = idempotent (A := A) (B := B) M := ext M.composite
    intro x
    have h : (e.hom ≫ F.map (projection (A := A) (B := B) M)) ≫ (F.map (inclusion (A := A) (B := B) M) ≫ e.inv) =
        e.hom ≫ F.map (idempotent (A := A) (B := B) M) ≫ e.inv := by
      rw [Category.assoc, ← Category.assoc (F.map (projection (A := A) (B := B) M)), ← F.map_comp, hm]
    exact (eval_eq h x).trans (hp x)

variable (T : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G)
    (d : T ⋙ SmoothRep.restrictSubgroupFunctor H ≅ SmoothRep.restrictSubgroupFunctor H ⋙ F)

/-- The first inclusion after applying the connected functor is natural for a
full map preserving the first support with induced map `a`. -/
theorem map_inclusion (f : A ⟶ A') (a : B ⟶ B')
    (hf : ∀ x : B, SmoothRep.hom f (M.inc x) = M'.inc (SmoothRep.hom a x)) :
    (F.map (inclusion (A := A) (B := B) M) ≫ d.inv.app A) ≫ (SmoothRep.restrictSubgroupFunctor H).map (T.map f) =
      F.map a ≫ F.map (inclusion (A := A') (B := B') M') ≫ d.inv.app A' := by
  have h : (inclusion (A := A) (B := B) M) ≫ (SmoothRep.restrictSubgroupFunctor H).map f = a ≫ inclusion (A := A') (B := B') M' := ext hf
  have hn := d.inv.naturality f
  change F.map ((SmoothRep.restrictSubgroupFunctor H).map f) ≫ d.inv.app A' = d.inv.app A ≫ (SmoothRep.restrictSubgroupFunctor H).map (T.map f) at hn
  erw [Category.assoc, ← hn, ← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc]

/-- The extended comparison is natural if the square commutes on the first
supports. Both vertical maps are maps of the full representations. -/
theorem compare_natural {U U' : Type t} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup U'] [Module ℂ U'] {V V' : Type s} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G U} {ρ' : Representation ℂ G U'}
    {π : Representation ℂ H V} {π' : Representation ℂ H V'}
    (N : D.SupportModel ρ π) (N' : D.SupportModel ρ' π')
    (b : B.representation.Equiv π) (b' : B'.representation.Equiv π')
    (f : A ⟶ A') (a : B ⟶ B') (g : ρ.IntertwiningMap ρ')
    (hf : ∀ x : B, SmoothRep.hom f (M.inc x) = M'.inc (SmoothRep.hom a x))
    (hg : ∀ x : B, g (N.inc (b x)) = N'.inc (b' (SmoothRep.hom a x))) :
    g.comp (M.compare N b).toIntertwiningMap =
      (M'.compare N' b').toIntertwiningMap.comp (SmoothRep.hom f) := by
  apply M.hom_ext
  intro x
  change g (M.compare N b (M.inc x)) = M'.compare N' b' (SmoothRep.hom f (M.inc x))
  rw [M.compare_inc, hf, M'.compare_inc, hg]

end SupportModel

namespace TerminalData
variable [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [Fintype ι] [LinearOrder ι]
    (C : D.TerminalData ι) (k : ℕ)
    {A A' : SmoothRep.{0,g,max g r} ℂ G} {B B' : SmoothRep.{0,g,max g r} ℂ H}
    (M : D.SupportModel A.representation B.representation)
    (M' : D.SupportModel A'.representation B'.representation)

/-- The first support of the signed terminal quotient is modelled by the ordinary
terminal quotient of the first support. -/
def mapModel : D.SupportModel ((C.fullFunctor.{i,g,r} k).obj A).representation
    ((C.connected.{i,g,r} k).obj B).representation :=
  SupportModel.send (A := A) (B := B) M (C.connected.{i,g,r} k)
    (Y := (C.fullFunctor.{i,g,r} k).obj A) ((C.restriction.{i,g,r} k).app A)
    (C.mapSupport.{i,g,r} k (A := A) M.proj) (fun _ => rfl)

/-- Extend a connected comparison on one support. The involutions determine the
comparison on the other support, with the signed action on the source. -/
def compare {Y : Type s} [AddCommGroup Y] [Module ℂ Y] {Z : Type t} [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ G Y} {π : Representation ℂ H Z} (N : D.SupportModel ρ π)
    (a : ((C.connected.{i,g,r} k).obj B).representation.Equiv π) :
    ((C.fullFunctor.{i,g,r} k).obj A).representation.Equiv ρ :=
  (C.mapModel.{i,g,r} k (A := A) (B := B) M).compare N a

/-- Naturality of the extended comparison. The full maps may be arbitrary so long
as their actions on the first supports realize the connected commutative square. -/
theorem compare_natural {U U' : Type t} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup U'] [Module ℂ U'] {V V' : Type s} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G U} {ρ' : Representation ℂ G U'}
    {π : Representation ℂ H V} {π' : Representation ℂ H V'}
    (N : D.SupportModel ρ π) (N' : D.SupportModel ρ' π')
    (b : ((C.connected.{i,g,r} k).obj B).representation.Equiv π)
    (b' : ((C.connected.{i,g,r} k).obj B').representation.Equiv π')
    (f : A ⟶ A') (a : B ⟶ B') (g : ρ.IntertwiningMap ρ')
    (hf : ∀ x : B, SmoothRep.hom f (M.inc x) = M'.inc (SmoothRep.hom a x))
    (hg : ∀ x : (C.connected.{i,g,r} k).obj B, g (N.inc (b x)) =
      N'.inc (b' (SmoothRep.hom ((C.connected.{i,g,r} k).map a) x))) :
    g.comp (C.compare k (A := A) (B := B) M N b).toIntertwiningMap =
      (C.compare k (A := A') (B := B') M' N' b').toIntertwiningMap.comp
        (SmoothRep.hom ((C.fullFunctor.{i,g,r} k).map f)) := by
  refine SupportModel.compare_natural (A := (C.fullFunctor.{i,g,r} k).obj A)
    (A' := (C.fullFunctor.{i,g,r} k).obj A') (B := (C.connected.{i,g,r} k).obj B)
    (B' := (C.connected.{i,g,r} k).obj B') (C.mapModel k (A := A) (B := B) M)
    (C.mapModel k (A := A') (B := B') M') N N' b b' _ ((C.connected.{i,g,r} k).map a) g ?_ hg
  have h := SupportModel.map_inclusion (A := A) (A' := A') (B := B) (B' := B') M M'
    (C.connected.{i,g,r} k) (C.fullFunctor.{i,g,r} k) (C.restriction.{i,g,r} k) f a hf
  exact SupportModel.eval_eq h

end TerminalData

section Induction
open Langlands.Induction
variable [IsTopologicalGroup G] {K : OpenSubgroup G} {E : IndexTwo K.toSubgroup}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {ι : Type i} [Fintype ι] [LinearOrder ι]
    (C : E.TerminalData ι) (k : ℕ)
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]
    (P : Subgroup G) (σ : Representation ℂ P V) (hP : P ≤ K.toSubgroup)
    (Q : Subgroup G) (τ : Representation ℂ Q W) (hQ : Q ≤ K.toSubgroup)

/-- Smooth induction on the identity component with the restricted coefficient. -/
abbrev connectedInduction : Langlands.SmoothRep.{0,g,max g r} ℂ K.toSubgroup :=
  Langlands.SmoothRep.of _ (smoothInduced_smooth (P.comap K.toSubgroup.subtype)
    (openSubgroupInducingRepresentation P K σ))

/-- For a parabolic and its opposite contained in the identity component, a
connected terminal comparison gives the full signed comparison at the same degree.
The two coefficients may include the respective normalization characters. -/
def compareInduction (a : ((C.connected.{i,g,r} k).obj
    (connectedInduction (K := K) P σ)).representation.Equiv
      (connectedInduction (K := K) Q τ).representation) :
    ((C.fullFunctor.{i,g,r} k).obj (Langlands.SmoothRep.of _ (smoothInduced_smooth P σ))).representation.Equiv
      (smoothInduced Q τ) :=
  C.compare k (A := Langlands.SmoothRep.of _ (smoothInduced_smooth P σ))
    (B := connectedInduction (K := K) P σ) (inducedModel K E P σ hP) (inducedModel K E Q τ hQ) a

end Induction
end Langlands.Aubert.Twisted.IndexTwo
