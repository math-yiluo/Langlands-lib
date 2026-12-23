import Langlands.Stabilization.Geometric.Descent.RationalLabelTransport
import Langlands.Stabilization.Geometric.Descent.CentralUnits

/-! # Central units acting on labels above a bounded semisimple lift -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Geometric.Descent.CentralQuotient

open GroupScheme GroupScheme.IdentityComponent

variable {F : Type u} [Field F] [NumberField F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    (h : CentralQuotient i q) (x : rationalPoints G)

theorem projectsTo_of_conjugate (z : rationalPoints Z.toGrp) (g : rationalPoints G)
    (hg : g⁻¹ * x * g = rationalPoints.map i z * x) : ∃ d, h.ProjectsTo x g d := by
  have hz : rationalPoints.map q (rationalPoints.map i z) = 1 := by
    rw [← MonoidHom.mem_ker, h.kernel]
    exact ⟨z, rfl⟩
  have he := congrArg (rationalPoints.map q) hg
  rw [map_mul, map_mul, map_inv, map_mul, hz, one_mul, mul_assoc, inv_mul_eq_iff_eq_mul] at he
  let C := fullCentralizer h.target (rationalPoints.map q x)
  have hg' : rationalPoints.map q g ∈ (SubgroupFunctor.range C.hom).carrier (𝟙_ _) := by
    have hu : toUnit (𝟙_ (Over (Spec (CommRingCat.of F)))) = 𝟙 _ := toUnit_unique _ _
    rw [C.represents.2, mem_pointCentralizer, hu, Category.id_comp]
    exact he.symm
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp hg'
  exact ⟨_, c, hc.symm, rfl⟩

variable {S : Finset (Place F)} {K : Levels G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hx : BoundedOutside S x)

include hS hK hx in
theorem classStabilizer_le_centralUnits : classStabilizer h.central x ≤ centralUnits S i K := by
  let := h.source.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro z hz
  rw [mem_classStabilizer, ConjClasses.mk_eq_mk_iff_isConj] at hz
  apply (mem_centralUnits_iff_bounded h.central hS hK z).mpr
  intro v hv
  obtain ⟨U, hu, hp⟩ := hx.conj hz v hv
  obtain ⟨V, hv', hb⟩ := hx v hv
  let a := localSection (rationalPoints.map i z) v
  let b := localSection x v
  have hc : Commute (a * b) b⁻¹ :=
    (localSection_commute h.central z v _).mul_left (Commute.refl b).inv_right
  have hab : a * b ∈ U := by simpa only [a, b, localSection, map_mul] using hp
  simpa only [mul_inv_cancel_right] using compact_subgroup_mul hc hu hv' hab (V.inv_mem hb)

variable {A : Type v} (ρ : RationalComponents h.target (rationalPoints.map q x) →* Equiv.Perm A)

/-- Equivalence by the central units of the chosen level above a fixed lift. -/
def UnitRelated (S : Finset (Place F)) (K : Levels G) (a b : A) : Prop :=
  ∃ z ∈ centralUnits S i K, h.TransportsLabel x ρ z a b

include hS hK hx in
theorem transportsLabel_mem_units {z : rationalPoints Z.toGrp} {a b : A}
    (ht : h.TransportsLabel x ρ z a b) : z ∈ centralUnits S i K := by
  obtain ⟨g, hg, _⟩ := ht
  apply h.classStabilizer_le_centralUnits x hS hK hx
  rw [mem_classStabilizer, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨g⁻¹, by rwa [inv_inv]⟩

include hS hK hx in
theorem unitRelated_iff (hc : RationalComponentRatioStatement.{u}) (a b : A) :
    h.UnitRelated x ρ S K a b ↔ ∃ d, ρ d a = b := by
  constructor
  · rintro ⟨z, _, g, _, d, _, hd⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    have ht := (h.transportsLabel_iff x ρ hc (h.displacement x hc d) a b).mpr ⟨d, hd, rfl⟩
    exact ⟨_, h.transportsLabel_mem_units x hS hK hx ρ ht, ht⟩

/-- Central units stabilizing the pair, as a subset of the entire rational torus. -/
def stabilizingUnits (S : Finset (Place F)) (K : Levels G) (a : A) : Set (rationalPoints Z.toGrp) :=
  {z | z ∈ centralUnits S i K ∧ h.TransportsLabel x ρ z a a}

include hS hK hx in
theorem stabilizingUnits_eq (hc : RationalComponentRatioStatement.{u}) (a : A) :
    h.stabilizingUnits x ρ S K a = (centralLabelStabilizer ρ (h.displacement x hc) a : Set _) := by
  ext z
  refine Iff.trans ?_ (h.transportsLabel_self_iff x ρ hc z a)
  exact ⟨fun ht => ht.2, fun ht => ⟨h.transportsLabel_mem_units x hS hK hx ρ ht, ht⟩⟩

end Langlands.Stabilization.Geometric.Descent.CentralQuotient
