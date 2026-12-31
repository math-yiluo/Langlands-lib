import Langlands.Stabilization.Geometric.Descent.ParameterComponentKernel

/-! # Fixed geometric components for the common torus action -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair

open GroupScheme GroupScheme.IdentityComponent GroupScheme.AlgebraicFundamentalGroup
open Singular Coefficient Elliptic Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
  {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (c : MatchedPair M h)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI

/-- A lift of Galois in the upper datum, acting through the common torus,
 preserves the intersection with the original centralizer Weyl group. -/
theorem intersection_invariant (σ : Γ) (w : c.intersection) :
    c.weyl.gal σ w.val ∈ c.intersection := by
  obtain ⟨z, hz, he⟩ := w.property
  obtain ⟨g, hg, hg'⟩ := c.realizes.2.2 σ
  exact ⟨_, ExtensionDatum.conj_mem_dual_of_mem hg hz,
    he.conjugated (c.ambient.D.le hg) hg' (matrixGalois_compatible N (bI) σ w.val)⟩

def conjugateWeyl (σ : Γ) : c.intersection →* c.intersection :=
  ((c.weyl.gal σ).toMonoidHom.comp c.intersection.subtype).codRestrict _ (c.intersection_invariant σ)

theorem conjugateWeyl_one (w : c.intersection) : c.conjugateWeyl 1 w = w := by
  apply Subtype.ext
  change c.weyl.gal 1 w.val = w.val
  rw [map_one]
  rfl

theorem conjugateWeyl_mul (σ τ : Γ) (w : c.intersection) :
    c.conjugateWeyl (σ * τ) w = c.conjugateWeyl σ (c.conjugateWeyl τ w) := by
  apply Subtype.ext
  change c.weyl.gal (σ * τ) w.val = c.weyl.gal σ (c.weyl.gal τ w.val)
  rw [map_mul]
  rfl

variable (hG : IsConnectedReductive G)

/-- Transport of a component by Galois on the common torus. -/
def conjugateComponent (σ : Γ) (q : c.geometricComponents) : c.geometricComponents :=
  c.componentMap hG (c.conjugateWeyl σ ((c.componentMap_surjective hG) q).choose)

theorem conjugateComponent_map (σ : Γ) (w : c.intersection) :
    c.conjugateComponent hG σ (c.componentMap hG w) = c.componentMap hG (c.conjugateWeyl σ w) := by
  let v := ((c.componentMap_surjective hG) (c.componentMap hG w)).choose
  have he := (c.componentMap_eq_iff hG v w).mp
    (((c.componentMap_surjective hG) (c.componentMap hG w)).choose_spec)
  apply (c.componentMap_eq_iff hG (c.conjugateWeyl σ v) _).mpr
  have hm := c.weyl.invariant σ _ he
  rw [map_mul, map_inv] at hm
  exact hm

theorem conjugateComponent_one (q : c.geometricComponents) : c.conjugateComponent hG 1 q = q := by
  obtain ⟨w, rfl⟩ := c.componentMap_surjective hG q
  rw [c.conjugateComponent_map, c.conjugateWeyl_one]

theorem conjugateComponent_mul (σ τ : Γ) (q : c.geometricComponents) :
    c.conjugateComponent hG (σ * τ) q = c.conjugateComponent hG σ (c.conjugateComponent hG τ q) := by
  obtain ⟨w, rfl⟩ := c.componentMap_surjective hG q
  rw [c.conjugateComponent_map, c.conjugateComponent_map, c.conjugateComponent_map, c.conjugateWeyl_mul]

/-- The action induced by the Galois module of the common torus.
 Comparison to a rational model requires compatible descent data. -/
def componentAction : Γ →* MulAut c.geometricComponents where
  toFun σ := {
    toFun := c.conjugateComponent hG σ
    invFun := c.conjugateComponent hG σ⁻¹
    left_inv := fun q => by rw [← c.conjugateComponent_mul, inv_mul_cancel, c.conjugateComponent_one]
    right_inv := fun q => by rw [← c.conjugateComponent_mul, mul_inv_cancel, c.conjugateComponent_one]
    map_mul' := by
      intro p q
      obtain ⟨v, rfl⟩ := c.componentMap_surjective hG p
      obtain ⟨w, rfl⟩ := c.componentMap_surjective hG q
      rw [← map_mul, c.conjugateComponent_map, map_mul, map_mul, c.conjugateComponent_map,
        c.conjugateComponent_map] }
  map_one' := MulEquiv.ext (c.conjugateComponent_one hG)
  map_mul' σ τ := MulEquiv.ext (c.conjugateComponent_mul hG σ τ)

abbrev fixedComponents := {q : c.geometricComponents // ∀ σ : Γ, c.componentAction hG σ q = q}

theorem fixed_iff (w : c.intersection) :
    (∀ σ : Γ, c.componentAction hG σ (c.componentMap hG w) = c.componentMap hG w) ↔
      w.val ∈ c.weyl.representatives := by
  have he (σ : Γ) : c.componentAction hG σ (c.componentMap hG w) = c.componentMap hG w ↔
      w.val⁻¹ * c.weyl.gal σ w.val ∈ c.weyl.connected := by
    rw [eq_comm, show c.componentAction hG σ (c.componentMap hG w) =
      c.componentMap hG (c.conjugateWeyl σ w) from c.conjugateComponent_map hG σ w]
    exact c.componentMap_eq_iff hG _ _
  constructor
  · intro hf
    refine ⟨⟨c.intersection_normalizes hG w.property, fun σ => (he σ).mp (hf σ)⟩, 0, ?_⟩
    rw [map_zero, add_zero, c.weyl.centralizes w.val w.property]
  · intro hw σ
    exact (he σ).mpr (hw.1.2 σ)

/-- Map the intersection restricted to representatives of fixed cosets. -/
def fixedMap : c.weyl.inner →* c.geometricComponents :=
  (c.componentMap hG).comp (c.weyl.representatives.subtype.comp c.weyl.inner.subtype |>.codRestrict
    c.intersection (fun w => w.property))

theorem fixedMap_ker : (c.fixedMap hG).ker = c.weyl.neutral.subgroupOf c.weyl.inner := by
  ext w
  exact c.componentMap_eq_one hG ⟨w.val.val, w.property⟩

theorem fixedMap_range (q : c.geometricComponents) :
    q ∈ (c.fixedMap hG).range ↔ ∀ σ : Γ, c.componentAction hG σ q = q := by
  constructor
  · rintro ⟨w, rfl⟩
    exact (c.fixed_iff hG ⟨w.val.val, w.property⟩).mpr w.val.property
  · intro hf
    obtain ⟨w, rfl⟩ := c.componentMap_surjective hG q
    exact ⟨⟨⟨w.val, (c.fixed_iff hG w).mp hf⟩, w.property⟩, rfl⟩

/-- Take fixed points after quotienting by the connected Weyl group. -/
def fixedEquiv : c.weyl.components ≃ c.fixedComponents hG :=
  (Subgroup.quotientEquivOfEq (c.fixedMap_ker hG).symm).trans
    ((QuotientGroup.quotientKerEquivRange (c.fixedMap hG)).toEquiv.trans
      (Equiv.subtypeEquivRight (c.fixedMap_range hG)))

theorem order_fixed : Nat.card B.D.Out =
    Nat.card ((base h).shifts (dualCentreMap hI hG i)) * Nat.card c.pairClasses *
      Nat.card (c.fixedComponents hG) := by
  rw [← Nat.card_congr (c.fixedEquiv hG)]
  exact c.order hG

end Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair
