import Langlands.Ngo.Endoscopy.Monodromy

/-! # Endoscopic data on schemes and the comparison with pointed data -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard EtaleRightTorsor

universe u v w t

variable {X X' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- Endoscopic data with a specified reduction of the ambient outer torsor. -/
structure TorsorDatum (D : BasedDatum.{v,w,t})
    (G : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)) where
  κ : DualTorus D
  b : (kappaRootDatum D κ).Base
  positive : IsKappaBase D κ b
  P : EtaleRightTorsor X (KappaPi0 D κ b)
  overG : ChangeOfGroup P G (kappaOG D κ b)

variable {D : BasedDatum.{v,w,t}} {G : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)}
  {x : Spec (.of Ω) ⟶ X} {ρG : endoscopicPiOne x →* basedAutomorphisms D.datum D.base}

namespace TorsorDatum

variable (d : TorsorDatum D G)

/-- The based datum of the endoscopic group. -/
abbrev H := kappaDatum D d.κ d.b

/-- Outer torsor of the endoscopic form with its reduction to the same frames. -/
structure Associated where
  Q : EtaleRightTorsor X (basedAutomorphisms d.H.datum d.H.base)
  overH : ChangeOfGroup d.P Q (kappaOH D d.κ d.b)

/-- Existence of the associated torsor by induction along the endoscopic outer map. -/
def associated (ind : InductionStatement.{u,max v w t}) : d.Associated where
  Q := (ind d.P (kappaOH D d.κ d.b)).1.choose
  overH := (ind d.P (kappaOH D d.κ d.b)).1.choose_spec.some

/-- The common reduction pulls back to a reduction on the new base. -/
def pullback (g : X' ⟶ X) : TorsorDatum D (G.pullback g) where
  κ := d.κ
  b := d.b
  positive := d.positive
  P := d.P.pullback g
  overG := d.overG.pullback g

/-- Associated torsors pull back with both frame maps. -/
def Associated.pullback (a : d.Associated) (g : X' ⟶ X) : (d.pullback g).Associated where
  Q := a.Q.pullback g
  overH := a.overH.pullback g

/-- The induced torsor after pullback agrees with the pulled-back induced torsor. -/
def associatedPullbackIso (ind : InductionStatement.{u,max v w t}) (g : X' ⟶ X) :
    ((d.associated ind).Q.pullback g).F ≅ ((d.pullback g).associated ind).Q.F :=
  ChangeOfGroup.comparison ind ((d.associated ind).overH.pullback g)
    ((d.pullback g).associated ind).overH

/-- A frame with monodromy induces both outer monodromies. -/
theorem outerMonodromy (a : d.Associated) {p : d.P.Frame x}
    {ρ : endoscopicPiOne x →* KappaPi0 D d.κ d.b} (hp : d.P.HasMonodromy x p ρ) :
    G.HasMonodromy x (d.overG.map.app (op (Over.mk x)) p) ((kappaOG D d.κ d.b).comp ρ) ∧
    a.Q.HasMonodromy x (a.overH.map.app (op (Over.mk x)) p) ((kappaOH D d.κ d.b).comp ρ) :=
  ⟨hp.change d.overG, hp.change a.overH⟩

/-- Forget the torsor presentation while retaining the monodromy of its frame. -/
def pointed {p : d.P.Frame x} {ρ : endoscopicPiOne x →* KappaPi0 D d.κ d.b}
    (hp : d.P.HasMonodromy x p ρ) (hG : (kappaOG D d.κ d.b).comp ρ = ρG) :
    SchemePointedDatum x D ρG where
  κ := d.κ
  b := d.b
  positive := d.positive
  ρκ := ρ
  locallyConstant := hp.1
  overG := hG

end TorsorDatum

namespace PointedDatum

variable (d : SchemePointedDatum x D ρG)

/-- A torsor realizing a pointed lift over a fixed geometric frame of the ambient torsor. -/
structure Realization (q : G.Frame x) where
  P : EtaleRightTorsor X (KappaPi0 D d.κ d.b)
  p : P.Frame x
  monodromy : P.HasMonodromy x p d.ρκ
  overG : ChangeOfGroup P G (kappaOG D d.κ d.b)
  frame_eq : overG.map.app (op (Over.mk x)) p = q

variable {d} {q : G.Frame x}

/-- Underlying endoscopic datum of a geometric realization. -/
def Realization.torsor (a : d.Realization q) : TorsorDatum D G :=
  ⟨d.κ, d.b, d.positive, a.P, a.overG⟩

@[simp] theorem Realization.pointed_torsor (a : d.Realization q) :
    a.torsor.pointed a.monodromy d.overG = d := rfl

theorem Realization.associated_monodromy (a : d.Realization q) (b : a.torsor.Associated) :
    b.Q.HasMonodromy x (b.overH.map.app (op (Over.mk x)) a.p) d.ρH :=
  a.monodromy.change b.overH

/-- A realization of the original monodromy pulls back to one of the restricted lift. -/
def Realization.pullback (g : X' ⟶ X) (t : Spec (.of Ω) ⟶ X')
    {ρG : endoscopicPiOne (t ≫ g) →* basedAutomorphisms D.datum D.base}
    {d : SchemePointedDatum (t ≫ g) D ρG} {q : G.Frame (t ≫ g)} (a : d.Realization q) :
    (SchemePointedDatum.pullback _ d g t rfl).Realization (G := G.pullback g) q where
  P := a.P.pullback g
  p := a.p
  monodromy := a.monodromy.pullback g t
  overG := a.overG.pullback g
  frame_eq := a.frame_eq

variable [ConnectedSpace X] [IsLocallyNoetherian X]

/-- Two realizations have a unique equivariant comparison preserving their frames. -/
theorem Realization.existsUnique_comparison (m : MonodromyStatement.{u,max v w t})
    (a b : d.Realization q) :
    ∃! c : ChangeOfGroup a.P b.P (MonoidHom.id _),
      c.map.app (op (Over.mk x)) a.p = b.p ∧ c.map ≫ b.overG.map = a.overG.map := by
  obtain ⟨c, hc, hu⟩ := (m x _).2.2.1 a.P a.p d.ρκ a.monodromy (MonoidHom.id _) b.P b.p
    b.monodromy
  refine ⟨c, ⟨hc, ?_⟩, fun c' h => hu c' h.1⟩
  have hq := a.monodromy.change a.overG
  rw [a.frame_eq] at hq
  have h := (m x _).2.2.1 a.P a.p d.ρκ a.monodromy (kappaOG D d.κ d.b) G q hq
  have he : (b.overG.comp c : ChangeOfGroup a.P G (kappaOG D d.κ d.b)) = a.overG := by
    apply h.unique _ a.frame_eq
    change b.overG.map.app _ (c.map.app _ a.p) = q
    rw [hc, b.frame_eq]
  exact congrArg ChangeOfGroup.map he

namespace Realization

variable (m : MonodromyStatement.{u,max v w t}) (a b : d.Realization q)

/-- The unique frame-preserving comparison is equivariant. -/
def compare : ChangeOfGroup a.P b.P (MonoidHom.id _) :=
  (existsUnique_comparison m a b).choose

theorem compare_frame : (compare m a b).map.app (op (Over.mk x)) a.p = b.p :=
  (existsUnique_comparison m a b).choose_spec.1.1

theorem compare_overG : (compare m a b).map ≫ b.overG.map = a.overG.map :=
  (existsUnique_comparison m a b).choose_spec.1.2

theorem compare_inv : (compare m a b).map ≫ (compare m b a).map = 𝟙 _ := by
  have h := existsUnique_comparison m a a
  have he : ((compare m b a).comp (compare m a b) :
      ChangeOfGroup a.P a.P (MonoidHom.id _)) = ChangeOfGroup.id _ := by
    apply h.unique _ ⟨rfl, Category.id_comp _⟩
    constructor
    · change (compare m b a).map.app _ ((compare m a b).map.app _ a.p) = a.p
      rw [compare_frame, compare_frame]
    · change ((compare m a b).map ≫ (compare m b a).map) ≫ a.overG.map = _
      rw [Category.assoc, compare_overG, compare_overG]
  exact congrArg ChangeOfGroup.map he

/-- The comparison is an isomorphism of the presheaves of frames. -/
def comparison : a.P.F ≅ b.P.F where
  hom := (compare m a b).map
  inv := (compare m b a).map
  hom_inv_id := compare_inv m a b
  inv_hom_id := compare_inv m b a

end Realization

/-- Realize the lift over a prescribed realization of the ambient monodromy. -/
theorem nonempty_realization (m : MonodromyStatement.{u,max v w t})
    (d : SchemePointedDatum x D ρG) (hq : G.HasMonodromy x q ρG) : Nonempty (d.Realization q) := by
  obtain ⟨P, p, hp⟩ := (m x _).1 d.ρκ d.locallyConstant
  rw [← d.overG] at hq
  obtain ⟨a, ha, _⟩ := (m x _).2.2.1 P p d.ρκ hp (kappaOG D d.κ d.b) G q hq
  exact ⟨⟨P, p, hp, a, ha⟩⟩

/-- A pointed lift can be realized together with both ambient and component frames. -/
theorem exists_realization (m : MonodromyStatement.{u,max v w t})
    (d : SchemePointedDatum x D ρG) :
    ∃ (G : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)) (q : G.Frame x),
      G.HasMonodromy x q ρG ∧ Nonempty (d.Realization q) := by
  obtain ⟨G, q, hq⟩ := (m x _).1 ρG d.ρG_locallyConstant
  exact ⟨G, q, hq, nonempty_realization m d hq⟩

end PointedDatum

namespace TorsorDatum

variable [ConnectedSpace X] [IsLocallyNoetherian X]
  (m : MonodromyStatement.{u,max v w t})
  (normal : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z))
  (d : TorsorDatum D G)

include m normal in
theorem exists_frame (x : Spec (.of Ω) ⟶ X) : Nonempty (d.P.Frame x) :=
  ((m x _).2.2.2 normal d.P).1

include m normal in
/-- A frame of the common reduction gives a unique lift of the ambient monodromy
computed in the induced frame. -/
theorem existsUnique_lift (p : d.P.Frame x)
    (hq : G.HasMonodromy x (d.overG.map.app (op (Over.mk x)) p) ρG) :
    ∃! ρ : endoscopicPiOne x →* KappaPi0 D d.κ d.b,
      d.P.HasMonodromy x p ρ ∧ (kappaOG D d.κ d.b).comp ρ = ρG := by
  obtain ⟨ρ, hρ⟩ := ((m x _).2.2.2 normal d.P).2 p
  exact ⟨ρ, ⟨hρ, (m x _).2.1 G _ _ _ (hρ.change d.overG) hq⟩,
    fun σ h => (m x _).2.1 d.P p σ ρ h.1 hρ⟩

/-- The original framed reduction realizes its induced pointed datum. -/
def realization {p : d.P.Frame x} {ρ : endoscopicPiOne x →* KappaPi0 D d.κ d.b}
    (hp : d.P.HasMonodromy x p ρ) (hG : (kappaOG D d.κ d.b).comp ρ = ρG) :
    (d.pointed hp hG).Realization (G := G) (d.overG.map.app (op (Over.mk x)) p) :=
  ⟨d.P, p, hp, d.overG, rfl⟩

omit [ConnectedSpace X] [IsLocallyNoetherian X] in
@[simp] theorem torsor_realization {p : d.P.Frame x}
    {ρ : endoscopicPiOne x →* KappaPi0 D d.κ d.b} (hp : d.P.HasMonodromy x p ρ)
    (hG : (kappaOG D d.κ d.b).comp ρ = ρG) :
    (d.realization hp hG).torsor = d := rfl

end TorsorDatum

end Langlands.Ngo
