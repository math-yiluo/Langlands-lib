import Langlands.Endoscopy.CoTempered.ComponentDirectCell
import Langlands.Representation.Jacquet.GroupHomTransport

/-! # Source Levi classes for a stable orbit -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support.StableCell
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
universe g i r u v l

section Quotient
variable {K : Type g} [Group K] {L : Type l} [Group L]
    {X : Type r} [AddCommGroup X] [Module ℂ X] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ K X} {τ : Representation ℂ K V}

private def descend (e : σ.Equiv τ) :
    Representation.Coinvariants σ ≃ₗ[ℂ] Representation.Coinvariants τ where
  toLinearMap := Representation.Coinvariants.map σ τ e.toIntertwiningMap
  invFun := Representation.Coinvariants.map τ σ e.symm.toIntertwiningMap
  left_inv x := by
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective σ x
    exact congrArg (Representation.Coinvariants.mk σ) (e.symm_apply_apply v)
  right_inv x := by
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective τ x
    exact congrArg (Representation.Coinvariants.mk τ) (e.apply_symm_apply v)

private def viaRange (p : K →* L) (ρ : Representation ℂ L V) (U : Subgroup L)
    (hp : p.range = U) (e : Representation.Equiv σ (ρ.comp p)) :
    Representation.Coinvariants σ ≃ₗ[ℂ] Jacquet.Localization.Coinvariants ρ U 1 :=
  (descend e).trans ((Jacquet.coinvariantsOfRangeEquiv p ρ U hp).trans
    (Submodule.quotEquivOfEq _ _ (Jacquet.Localization.relations_one ρ U).symm))
end Quotient

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} {C : IndexTwo.TerminalData D ι} {s : Finset ι} {Q : Subgroup H}
    {w : H} (c : StableCell C s Q w) (σ : Induction.SmoothRep.{0,g,r} ℂ Q)
    {L : Type l} [Group L] (p : Q →* L) (χ : L →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L V)
    (e : σ.obj.ρ.Equiv ((twist χ ρ).comp p))

/-- Project the intersection of the stabilizer and target radical to the source Levi. -/
abbrev radicalMap : c.diagram.I →* L :=
  p.comp ((stabilizerToInducing Q (C.P s) w).comp c.diagram.onIntersection)

variable (U : Subgroup L) (hr : (c.radicalMap p).range = U) (hχ : U ≤ χ.ker)

private def radicalEquiv : Representation.Equiv
    ((c.restricted σ).comp c.diagram.onIntersection) (ρ.comp (c.radicalMap p)) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' x := by
    apply LinearMap.ext
    intro v
    have hx : χ (c.radicalMap p x) = 1 :=
      hχ (hr ▸ (show c.radicalMap p x ∈ (c.radicalMap p).range from ⟨x, rfl⟩))
    let z := stabilizerToInducing Q (C.P s) w (c.diagram.onIntersection x)
    change e (σ.obj.ρ z v) = ρ (c.radicalMap p x) (e v)
    refine (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z v).trans ?_
    change (χ (c.radicalMap p x) : ℂ) • ρ (c.radicalMap p x) (e v) = _
    rw [hx, Units.val_one, one_smul]

/-- Identification with the Jacquet space of the original Levi representation. -/
def sourceEquiv : c.diagram.fibre (c.restricted σ) ≃ₗ[ℂ] Jacquet.Localization.Coinvariants ρ U 1 :=
  viaRange (c.radicalMap p) ρ U hr (c.radicalEquiv σ p χ ρ e U hr hχ)

theorem sourceEquiv_class (v : σ.obj) :
    c.sourceEquiv σ p χ ρ e U hr hχ (c.classOf σ v) =
      Jacquet.Localization.mk ρ U 1 (e v) := rfl

variable {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)

/-- The Levi coordinate in the stabilizer, evaluated in the source subgroup. -/
def sourcePoint : R →* Q :=
  (stabilizerToInducing Q (C.M s) w).comp (splitStagesProjection hR (C.dec s).projection hJ)

variable [T2Space H]

/-- Relative Haar factor evaluated on the projected Levi coordinate. -/
def ratio : R →* ℂˣ := by
  letI : LocallyCompactSpace (C.P s) := c.hcP.locallyCompactSpace
  exact c.diagram.character.comp (splitStagesProjection hR (C.dec s).projection
    (fun x => (hJ x).trans (c.mem_J _).symm))

theorem refined_class (x : R) (v : σ.obj) :
    c.refined σ hR hJ x (c.classOf σ v) = (c.ratio hR hJ x : ℂ) •
      c.classOf σ (σ.obj.ρ (sourcePoint hR hJ x) v) := rfl

/-- Both scalar factors in the source action, before any modulus identity. -/
theorem sourceEquiv_action (x : R) (v : σ.obj) :
    c.sourceEquiv σ p χ ρ e U hr hχ (c.refined σ hR hJ x (c.classOf σ v)) =
      ((c.ratio hR hJ x * χ (p (sourcePoint hR hJ x)) : ℂˣ) : ℂ) •
        Jacquet.Localization.mk ρ U 1 (ρ (p (sourcePoint hR hJ x)) (e v)) := by
  rw [c.refined_class σ hR hJ, map_smul, c.sourceEquiv_class σ p χ ρ e U hr hχ]
  have h (z : Q) : e (σ.obj.ρ z v) = (χ (p z) : ℂ) • ρ (p z) (e v) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z v
  rw [h, map_smul, smul_smul, Units.val_mul]

local notation "Z" => Jacquet.Localization.Coinvariants ρ U 1
local notation "q" => Jacquet.Localization.mk ρ U 1

include hr hχ in
/-- Identify the actions of the refined parabolic and the outside operator
using only the original Levi representation and the two characters. -/
theorem presented_of_source (B : Module.End ℂ σ.obj)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (c.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    {F : Piece.{g,u} H} {τ : Representation ℂ R (Z)} {T : Module.End ℂ (Z)}
    (m : Presented D R τ T F)
    (hτ : ∀ (x : R) (v : V), τ x (q v) =
      ((c.ratio hR hJ x * χ (p (sourcePoint hR hJ x)) : ℂˣ) : ℂ) •
        q (ρ (p (sourcePoint hR hJ x)) v))
    (hT : ∀ v, q (e (B (σ.obj.ρ c.y v))) = T (q (e v))) :
    Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F := by
  let b : (c.refined σ hR hJ).Equiv τ :=
    { toLinearEquiv := c.sourceEquiv σ p χ ρ e U hr hχ
      isIntertwining' := fun x => by
        apply LinearMap.ext
        intro z
        obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective
          ((c.restricted σ).comp c.diagram.onIntersection) z
        exact (c.sourceEquiv_action σ p χ ρ e U hr hχ hR hJ x v).trans (hτ x (e v)).symm }
  exact c.presented_of_coefficient σ B hB hR hJ m b hT

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support.StableCell
