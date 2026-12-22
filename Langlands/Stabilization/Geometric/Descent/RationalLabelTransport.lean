import Langlands.Stabilization.Geometric.Descent.ComponentMultiplicity
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatio

/-! # Rational conjugation of a semisimple lift together with a label -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent

namespace CentralQuotient

variable {F : Type u} [Field F] [CharZero F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    (h : CentralQuotient i q) (x : rationalPoints G)

/-- The quotient component represented by the image of a rational conjugator. -/
def ProjectsTo (g : rationalPoints G) (d : RationalComponents h.target (rationalPoints.map q x)) :
    Prop :=
  ∃ c : rationalPoints (fullCentralizer h.target (rationalPoints.map q x)).group,
    rationalPoints.map q g = rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c ∧
    rationalComponentProjection _ c = d

theorem projectsTo_surjective (d : RationalComponents h.target (rationalPoints.map q x)) :
    ∃ g, h.ProjectsTo x g d := by
  obtain ⟨c, rfl⟩ := rationalComponentProjection_surjective _ d
  obtain ⟨g, hg⟩ := h.surjective
    (rationalPoints.map (fullCentralizer h.target (rationalPoints.map q x)).hom c)
  exact ⟨g, c, hg, rfl⟩

theorem projectsTo_unique (g : rationalPoints G) {a b : RationalComponents h.target
    (rationalPoints.map q x)} (ha : h.ProjectsTo x g a) (hb : h.ProjectsTo x g b) : a = b := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨d, hd, rfl⟩ := hb
  let C := fullCentralizer h.target (rationalPoints.map q x)
  let := C.closed.mono_overHom
  exact congrArg (rationalComponentProjection C.group) ((cancel_mono C.hom.hom.hom).mp
    (hc.symm.trans hd))

/-- Map on components of full centralizers of the chosen lift and its projection. -/
abbrev liftComponentMap : RationalComponents h.source x →*
    RationalComponents h.target (rationalPoints.map q x) :=
  rationalComponentMap (fullCentralizerMap h.source h.target x q)

theorem projectsTo_liftComponentMap (c : rationalPoints (fullCentralizer h.source x).group) :
    h.ProjectsTo x (rationalPoints.map (fullCentralizer h.source x).hom c)
      (h.liftComponentMap x (rationalComponentProjection _ c)) := by
  refine ⟨rationalPoints.map (fullCentralizerMap h.source h.target x q) c, ?_, rfl⟩
  have he := congrArg (fun f => rationalPoints.map f c)
    (fullCentralizerMap_comp h.source h.target x q)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using he.symm

variable {A : Type v} (ρ : RationalComponents h.target (rationalPoints.map q x) →* Equiv.Perm A)

/-- A conjugator taking the translated semisimple lift back to the original one,
and carrying the first unipotent label to the second. -/
def TransportsLabel (z : rationalPoints Z.toGrp) (a b : A) : Prop :=
  ∃ g : rationalPoints G, g⁻¹ * x * g = rationalPoints.map i z * x ∧
    ∃ d, h.ProjectsTo x g d ∧ ρ d a = b

variable (hc : RationalComponentRatioStatement.{u})

/-- Central commutator from the rational component sequence. -/
def displacement (hc : RationalComponentRatioStatement.{u}) :
    RationalComponents h.target (rationalPoints.map q x) →* rationalPoints Z.toGrp :=
  (hc F Z G Q i q h x).2.2.1.choose

theorem displacement_ker : (h.displacement x hc).ker = (h.liftComponentMap x).range :=
  (hc F Z G Q i q h x).2.2.1.choose_spec.1

theorem displacement_range : (h.displacement x hc).range = classStabilizer h.central x :=
  (hc F Z G Q i q h x).2.2.1.choose_spec.2.1

theorem displacement_eq (g : rationalPoints G) (d : RationalComponents h.target (rationalPoints.map q x))
    (hg : h.ProjectsTo x g d) : rationalPoints.map i (h.displacement x hc d) * x = g⁻¹ * x * g := by
  obtain ⟨c, he, rfl⟩ := hg
  exact eq_mul_inv_iff_mul_eq.mp ((hc F Z G Q i q h x).2.2.1.choose_spec.2.2 c g he)

theorem transportsLabel_iff (z : rationalPoints Z.toGrp) (a b : A) :
    h.TransportsLabel x ρ z a b ↔ ∃ d, ρ d a = b ∧ h.displacement x hc d = z := by
  constructor
  · rintro ⟨g, hg, d, hd, hab⟩
    refine ⟨d, hab, ?_⟩
    let := h.closed.mono_overHom
    apply (cancel_mono i.hom.hom).mp
    exact mul_right_cancel ((h.displacement_eq x hc g d hd).trans hg)
  · rintro ⟨d, hab, rfl⟩
    obtain ⟨g, hg⟩ := h.projectsTo_surjective x d
    exact ⟨g, (h.displacement_eq x hc g d hg).symm, d, hg, hab⟩

theorem transportsLabel_one_iff (hc : RationalComponentRatioStatement.{u}) (a b : A) :
    h.TransportsLabel x ρ 1 a b ↔ ∃ c, ρ (h.liftComponentMap x c) a = b := by
  rw [h.transportsLabel_iff x ρ hc]
  constructor
  · rintro ⟨d, hab, hd⟩
    obtain ⟨c, rfl⟩ := show d ∈ (h.liftComponentMap x).range by rw [← h.displacement_ker x hc]; exact hd
    exact ⟨c, hab⟩
  · rintro ⟨c, hab⟩
    refine ⟨_, hab, ?_⟩
    rw [← MonoidHom.mem_ker, h.displacement_ker x hc]
    exact ⟨c, rfl⟩

theorem transportsLabel_self_iff (z : rationalPoints Z.toGrp) (a : A) :
    h.TransportsLabel x ρ z a a ↔ z ∈ centralLabelStabilizer ρ (h.displacement x hc) a :=
  (h.transportsLabel_iff x ρ hc z a a).trans (mem_centralLabelStabilizer _ _ _ _).symm

theorem labelStabilizer_card (a : A) :
    Nat.card (componentStabilizer (ρ.comp (h.liftComponentMap x)) a) *
      Nat.card (centralLabelStabilizer ρ (h.displacement x hc) a) =
    Nat.card (componentStabilizer ρ a) :=
  componentStabilizer_card ρ _ _ (hc F Z G Q i q h x).2.1 (h.displacement_ker x hc) a

end CentralQuotient
end Langlands.Stabilization.Geometric.Descent
