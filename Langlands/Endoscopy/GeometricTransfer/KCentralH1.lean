import Langlands.Endoscopy.GeometricTransfer.KOrbitClasses
import Langlands.Endoscopy.LocalDuality.TorusCup

/-! # The centralizer cohomology fiber for real K-space conjugacy -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open MW SimultaneousTransfer LocalDuality

local notation "L" => AlgebraicClosure ℝ
local notation "Γ" => (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ)
local notation "B" => CommAlgCat.of ℝ (AlgebraicClosure ℝ)

variable {K : KSpace} {p : K.points} (m : SemisimpleModel (K.θ p.1) p.2)

/-- The preimage in centralizer cohomology of the simply connected image. -/
def classFiber : Set (SchemeH1 ℝ L m.Z) :=
  {a | schemeH1Map ℝ L m.i a ∈ Set.range
    (schemeH1Map ℝ L ((K.family.component p.1).π ≫ (K.family.component p.1).d))}

theorem central_iff_mem (x : K.Geo p.1) :
    twistedAction (K.θ p.1) x (basePoint K p) = basePoint K p ↔
      ∃ y : GeometricPoints m.Z, y ≫ m.i.hom.hom = x := by
  rw [← SubgroupFunctor.mem_range, m.represents.2, mem_endomorphismFixedSubgroup,
    adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  rw [twistedAction, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  exact eq_comm

private theorem incl_injective :
    Function.Injective (fun y : GeometricPoints m.Z => y ≫ m.i.hom.hom) := by
  have := m.represents.1
  exact fun _ _ h => (cancel_mono m.i.hom.hom).mp h

namespace CentralCocycle
variable (z : CentralCocycle K p)

def liftPoint (σ : Gamma) : GeometricPoints m.Z :=
  Classical.choose ((central_iff_mem m _).mp (z.central σ))

theorem liftPoint_spec (σ : Gamma) : z.liftPoint m σ ≫ m.i.hom.hom = z.val σ :=
  Classical.choose_spec ((central_iff_mem m _).mp (z.central σ))

/-- The cocycle read in the represented centralizer. -/
def liftCocycle : TwistedConjugacy.Cocycle Γ (m.Z.affinePoints B) :=
  ⟨z.liftPoint m, fun σ τ => by
    apply incl_injective m
    change z.liftPoint m (σ * τ) ≫ m.i.hom.hom =
      (z.liftPoint m σ * (galArrow σ ≫ z.liftPoint m τ)) ≫ m.i.hom.hom
    rw [MonObj.mul_comp, Category.assoc, liftPoint_spec, liftPoint_spec, liftPoint_spec, cocycle]⟩

/-- Image in the Library cohomology set of the centralizer group scheme. -/
def toH1 : SchemeH1 ℝ L m.Z :=
  lcClass (z.liftCocycle m) (by
    let f : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
    let : FiniteDimensional ℝ L := FiniteDimensional.of_injective f.toLinearMap f.injective
    exact IsLocallyConstant.of_discrete _)

theorem mem_fiber : z.toH1 m ∈ classFiber m := by
  obtain ⟨c, hc, g, hg⟩ := z.lifts
  let b : TwistedConjugacy.Cocycle Γ ((K.family.component p.1).sc.affinePoints B) :=
    ⟨c, hc.2⟩
  refine ⟨lcClass b hc.1, Subtype.ext (Quotient.sound ⟨g, fun σ => ?_⟩)⟩
  change z.liftPoint m σ ≫ m.i.hom.hom = g⁻¹ * (K.family.component p.1).project (c σ) *
    (galArrow σ ≫ g)
  rw [liftPoint_spec, hg]

theorem toH1_eq_iff (w : CentralCocycle K p) : z.toH1 m = w.toH1 m ↔ z.toClass = w.toClass := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Quotient.exact (congrArg Subtype.val h)
    apply Quotient.sound
    refine ⟨s ≫ m.i.hom.hom, (central_iff_mem m _).mpr ⟨s, rfl⟩, fun σ => ?_⟩
    change ∀ σ : Gamma, w.liftPoint m σ = s⁻¹ * z.liftPoint m σ * (galArrow σ ≫ s) at hs
    rw [← w.liftPoint_spec m, hs, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc, liftPoint_spec]
  · intro h
    obtain ⟨s, hs, he⟩ := Quotient.exact h
    obtain ⟨t, rfl⟩ := (central_iff_mem m _).mp hs
    apply Subtype.ext
    refine Quotient.sound ⟨t, fun σ => ?_⟩
    apply incl_injective m
    change w.liftPoint m σ ≫ m.i.hom.hom = (t⁻¹ * z.liftPoint m σ * (galArrow σ ≫ t)) ≫ m.i.hom.hom
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, liftPoint_spec,
      liftPoint_spec, he]

end CentralCocycle
open CentralCocycle

theorem mem_classFiber (a : SchemeH1 ℝ L m.Z) :
    a ∈ classFiber m ↔ ∃ z : CentralCocycle K p, z.toH1 m = a := by
  refine ⟨?_, by rintro ⟨z, rfl⟩; exact z.mem_fiber m⟩
  rintro ⟨b, he⟩
  obtain ⟨c, hc, hc'⟩ := b.property
  obtain ⟨d, hd, hd'⟩ := a.property
  have hb : b = lcClass c hc := Subtype.ext hc'.symm
  have ha : a = lcClass d hd := Subtype.ext hd'.symm
  rw [ha, hb] at he
  obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val he)
  let z : CentralCocycle K p := {
    val := fun σ => d.val σ ≫ m.i.hom.hom
    central := fun σ => (central_iff_mem m _).mpr ⟨_, rfl⟩
    lifts := ⟨c.val, ⟨hc, c.property⟩, g, hg⟩ }
  refine ⟨z, Subtype.ext ?_⟩
  have h : z.liftCocycle m = d := by
    apply Subtype.ext
    funext σ
    apply incl_injective m
    exact z.liftPoint_spec m σ
  exact (congrArg (Quotient.mk _) h).trans hd'

/-- Cohomology classes of corrected conjugators in the represented centralizer. -/
def classEquiv : Class K p ≃ classFiber m :=
  Equiv.ofBijective (Quotient.lift (fun z : CentralCocycle K p =>
    (⟨z.toH1 m, z.mem_fiber m⟩ : classFiber m)) (fun z w h =>
      Subtype.ext ((z.toH1_eq_iff m w).mpr (Quotient.sound h)))) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ z =>
        induction y using Quotient.inductionOn with
        | _ w => exact fun h => (z.toH1_eq_iff m w).mp (congrArg Subtype.val h)
    · rintro ⟨a, ha⟩
      obtain ⟨z, hz⟩ := (mem_classFiber m a).mp ha
      exact ⟨z.toClass, Subtype.ext hz⟩)

theorem classEquiv_apply (z : CentralCocycle K p) : (classEquiv m z.toClass).val = z.toH1 m := rfl

/-- The rational orbits in a real K-space geometric class correspond exactly
to the preimage under the centralizer map of the simply connected image. -/
def rationalClassEquiv : Quotient (rationalClasses K p) ≃ classFiber m :=
  (orbitEquiv K p).trans (classEquiv m)

end Langlands.Endoscopy.GeometricTransfer.KFrame
