import Langlands.GroupScheme.TorsorInverse

/-! # Transition elements for a generic frame and disc frames -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace Langlands.Endoscopy.Weighted

/-- The generic test and disc tests with their punctured overlaps. -/
structure FrameDiagram (Y : Scheme.{u}) (ι₀ : Type v) where
  generic : Over Y
  disc : ι₀ → Over Y
  puncture : ι₀ → Over Y
  field : ∀ i, puncture i ⟶ generic
  incl : ∀ i, puncture i ⟶ disc i

namespace FrameDiagram

variable {Y : Scheme.{u}} {ι₀ : Type v} (L : FrameDiagram Y ι₀) (H : GroupScheme Y)

abbrev Loops := ∀ i, L.puncture i ⟶ H.X

/-- Restrict one generic point to every puncture. -/
def diagonal : (L.generic ⟶ H.X) →* L.Loops H where
  toFun a i := L.field i ≫ a
  map_one' := by ext1 i; exact MonObj.comp_one _
  map_mul' a b := by ext1 i; exact MonObj.comp_mul _ _ _

/-- Restrict integral points independently at the different discs. -/
def integral : (∀ i, L.disc i ⟶ H.X) →* L.Loops H where
  toFun a i := L.incl i ≫ a i
  map_one' := by ext1 i; exact MonObj.comp_one _
  map_mul' a b := by ext1 i; exact MonObj.comp_mul _ _ _

theorem mem_integral (a : L.Loops H) : a ∈ (L.integral H).range ↔
    ∀ i, ∃ d : L.disc i ⟶ H.X, L.incl i ≫ d = a i := by
  constructor
  · rintro ⟨d,rfl⟩ i
    exact ⟨d i,rfl⟩
  · intro h
    choose d hd using h
    exact ⟨d,funext hd⟩

variable {L H}

/-- The transition carries the disc section to the generic section on each puncture. -/
def Realizes (a : L.Loops H) (F : FppfTorsor H) : Prop :=
  ∃ (p : L.generic ⟶ F.X) (q : ∀ i, L.disc i ⟶ F.X),
    ∀ i, a i • (L.incl i ≫ q i) = L.field i ≫ p

variable {a b : L.Loops H} {F G : FppfTorsor H}

/-- Read the transition from a system of sections. -/
def transition (L : FrameDiagram Y ι₀) (F : FppfTorsor H)
    (p : L.generic ⟶ F.X) (q : ∀ i, L.disc i ⟶ F.X) : L.Loops H :=
  fun i => F.difference (L.incl i ≫ q i) (L.field i ≫ p)

theorem realizes_transition (p : L.generic ⟶ F.X) (q : ∀ i, L.disc i ⟶ F.X) :
    Realizes (L.transition F p q) F := ⟨p,q,fun _ => F.difference_smul _ _⟩

theorem Realizes.map (ha : Realizes a F) (e : F ⟶ G) : Realizes a G := by
  obtain ⟨p,q,h⟩ := ha
  refine ⟨p ≫ e.iso.hom, fun i => q i ≫ e.iso.hom, fun i => ?_⟩
  rw [← Category.assoc, ← Category.assoc, ← e.equivariant, h]

theorem Realizes.product (ha : Realizes a F) (hb : Realizes b G) (D : ContractedProduct F G) :
    Realizes (a * b) D.Q := by
  obtain ⟨p,q,h⟩ := ha
  obtain ⟨r,s,g⟩ := hb
  refine ⟨lift p r ≫ D.q, fun i => lift (q i) (s i) ≫ D.q, fun i => ?_⟩
  rw [Pi.mul_apply, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift,
    ← h, ← g, D.smul_left, D.smul_right, mul_smul]

variable [IsCommMonObj H.X]

theorem Realizes.inverse (ha : Realizes a F) : Realizes a⁻¹ F.inverse := by
  obtain ⟨p,q,h⟩ := ha
  refine ⟨p,q,fun i => ?_⟩
  rw [F.inverse_smul, Pi.inv_apply, inv_inv]
  exact h i

variable [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- The generic and disc frames of the trivial torsor give exactly the principal
and integral factors, with the disc frame inverted. -/
theorem realizes_trivial : Realizes a (trivial H) ↔
    a ∈ (L.diagonal H).range ⊔ (L.integral H).range := by
  rw [Subgroup.mem_sup]
  constructor
  · rintro ⟨p,q,h⟩
    refine ⟨L.diagonal H p, ⟨p,rfl⟩, (L.integral H q)⁻¹, Subgroup.inv_mem _ ⟨q,rfl⟩, ?_⟩
    funext i
    change (L.field i ≫ p) * (L.incl i ≫ q i)⁻¹ = a i
    exact (eq_mul_inv_iff_mul_eq.mpr (h i)).symm
  · rintro ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩
    refine ⟨p,q⁻¹,fun i => ?_⟩
    change (L.field i ≫ p) * (L.incl i ≫ q i) * L.integral H (q⁻¹) i = L.field i ≫ p
    rw [map_inv, Pi.inv_apply]
    exact mul_inv_cancel_right _ _

/-- A change of generic and disc frames exhausts the ambiguity of the transition. -/
theorem Realizes.iff_div (ha : Realizes a F) : Realizes b F ↔
    b / a ∈ (L.diagonal H).range ⊔ (L.integral H).range := by
  obtain ⟨p,q,h⟩ := ha
  rw [← realizes_trivial]
  constructor
  · rintro ⟨r,s,g⟩
    refine ⟨F.difference p r, fun i => F.difference (q i) (s i), fun i => ?_⟩
    change (b i / a i) * (L.incl i ≫ F.difference (q i) (s i)) =
      L.field i ≫ F.difference p r
    rw [F.comp_difference, F.comp_difference]
    symm
    apply F.difference_eq
    rw [← h, ← g, mul_comm, mul_smul, div_eq_mul_inv, mul_smul, inv_smul_smul,
      ← mul_smul, mul_comm, mul_smul, F.difference_smul]
  · rintro ⟨r,s,g⟩
    refine ⟨r • p, fun i => s i • q i, fun i => ?_⟩
    specialize g i
    change (b i / a i) * (L.incl i ≫ s i) = L.field i ≫ r at g
    rw [ModObj.comp_smul, ModObj.comp_smul, ← h, ← mul_smul, ← mul_smul, ← g]
    congr 1
    rw [mul_right_comm, div_mul_cancel]

end FrameDiagram
end Langlands.Endoscopy.Weighted
