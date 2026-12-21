import Langlands.Endoscopy.CoTempered.TerminalComparison

/-! # Operator models built from the full terminal comparison -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory

universe g h r s
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    {V W V' W' : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {ρ' : Representation ℂ G V'} {σ' : Representation ℂ G W'}

/-- Identify a full functor on one induction with the connected functor on
restriction and with the target representation up to a common character. -/
structure TerminalOperatorModel (j : H →* G) (Q : ObjectProperty (SmoothRep.{0,h,r} ℂ H))
    (D : Q.FullSubcategory ⥤ Q.FullSubcategory)
    (F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G)
    (χ : G →* ℂˣ) (ρ : Representation ℂ G V) (σ : Representation ℂ G W) where
  trivial : ∀ h : H, χ (j h) = 1
  smooth : IsSmooth (ρ.comp j)
  mem : Q (SmoothRep.of _ smooth)
  source : IsSmooth (σ.comp j)
  belongs : Q (SmoothRep.of _ source)
  full : IsSmooth σ
  ident : Representation.Equiv ((F.obj (SmoothRep.of σ full)).representation.comp j)
    (D.obj (restrictObj Q j σ source belongs)).obj.representation
  total : (F.obj (SmoothRep.of σ full)).representation.Equiv (twist χ ρ)

namespace TerminalOperatorModel
variable {j : H →* G} {Q : ObjectProperty (SmoothRep.{0,h,r} ℂ H)}
    {D : Q.FullSubcategory ⥤ Q.FullSubcategory}
    {F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G} {χ : G →* ℂˣ}
    (M : TerminalOperatorModel j Q D F χ ρ σ) (N : TerminalOperatorModel j Q D F χ ρ' σ')

/-- The common connected comparison to use in every piece. -/
def comparison : D.obj (restrictObj Q j σ M.source M.belongs) ≅ restrictObj Q j ρ M.smooth M.mem :=
  ObjectProperty.isoMk _ (SmoothRep.mkIso (M.ident.symm.trans {
    toLinearEquiv := M.total.toLinearEquiv
    isIntertwining' h := by
      apply LinearMap.ext
      intro x
      change M.total ((F.obj (SmoothRep.of σ M.full)).representation (j h) x) =
        ρ (j h) (M.total x)
      have e := Representation.IntertwiningMap.isIntertwining _ _ M.total.toIntertwiningMap (j h) x
      change M.total ((F.obj (SmoothRep.of σ M.full)).representation (j h) x) =
        (χ (j h) : ℂ) • ρ (j h) (M.total x) at e
      rwa [M.trivial, Units.val_one, one_smul] at e }))

/-- The full map on targets, allowing arbitrary maps between the two sources. -/
def transport (f : σ.IntertwiningMap σ') : ρ.IntertwiningMap ρ' :=
  untwistIntertwining χ (N.total.toIntertwiningMap.comp
    ((SmoothRep.hom (F.map (SmoothRep.ofHom (A := SmoothRep.of σ M.full)
      (B := SmoothRep.of σ' N.full) f))).comp M.total.symm.toIntertwiningMap))

/-- The exact square needed for the connected identification on a map. -/
def Natural (f : σ.IntertwiningMap σ') : Prop :=
  ∀ x : F.obj (SmoothRep.of σ M.full),
    N.ident (SmoothRep.hom (F.map (SmoothRep.ofHom (A := SmoothRep.of σ M.full)
      (B := SmoothRep.of σ' N.full) f)) x) =
    SmoothRep.hom (D.map (restrictHom Q j M.source M.belongs N.source N.belongs f)).hom (M.ident x)

/-- The connected transport is literally the restriction of the full map. This
does not require the map to preserve a support decomposition. -/
theorem restrict_transport (f : σ.IntertwiningMap σ') (h : M.Natural N f) :
    dualMap D M.comparison N.comparison (restrictHom Q j M.source M.belongs N.source N.belongs f) =
      restrictHom Q j M.smooth M.mem N.smooth N.mem (M.transport N f) := by
  apply Q.hom_ext
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply DFunLike.ext
  intro y
  change N.total (N.ident.symm (SmoothRep.hom (D.map (restrictHom Q j M.source M.belongs
    N.source N.belongs f)).hom (M.ident (M.total.symm y)))) =
    N.total (SmoothRep.hom (F.map (SmoothRep.ofHom (A := SmoothRep.of σ M.full)
      (B := SmoothRep.of σ' N.full) f)) (M.total.symm y))
  rw [← h, Representation.Equiv.symm_apply_apply]

/-- On an invertible operator the same transport gives a linear automorphism. -/
def automorphism (R : σ.IntertwiningMap σ) (hR : Function.Bijective R) : V ≃ₗ[ℂ] V :=
  M.total.symm.toLinearEquiv.trans ((SmoothRep.equivOfIso (F.mapIso
    (SmoothRep.mkIso (A := SmoothRep.of σ M.full) (B := SmoothRep.of σ M.full)
      (R.ofBijective hR)))).toLinearEquiv.trans M.total.toLinearEquiv)

variable {L : Type h} [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,h,r} ℂ L)}
    [D.Additive] [D.Linear ℂ] [D.Faithful]
    (I : QL.FullSubcategory ⥤ Q.FullSubcategory) [I.Additive] [I.Linear ℂ]
    (A : ρ.IntertwiningMap ρ) (R : σ.IntertwiningMap σ) (hR : Function.Bijective R)
    (nat : ∀ f : σ.IntertwiningMap σ, M.Natural M f)

/-- Build the operator model with the same comparison for the operator and all
other endomorphisms. -/
def model : AubertModel.{g,r,h} ρ A σ R where
  H := H
  L := L
  restrict := j
  Q := Q
  QL := QL
  smooth := M.smooth
  mem := M.mem
  temperedSmooth := M.source
  temperedMem := M.belongs
  D := D
  I := I
  ι := M.comparison
  B := M.automorphism R hR
  transports v := by
    rw [M.restrict_transport M R (nat R)]
    rfl

/-- All transported endomorphisms on the constructed model are full-group maps. -/
theorem fullEndomorphisms (stable : Q.IsStableUnderRetracts) :
    (M.model I A R hR nat).FullEndomorphisms :=
  ⟨stable, fun f => ⟨M.transport M f, M.restrict_transport M f (nat f)⟩⟩

end TerminalOperatorModel
end Langlands.Endoscopy.CoTempered
