import Langlands.Weil.Local.SepClosedTopology
import Langlands.Algebra.BrauerComparison.SeparableRestriction
import Langlands.Endoscopy.Weighted.DiagramMatchingTransportReduction

/-! # The Weil projection and inertia of a reference action -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.WeylCup
open GroupScheme LocalGalois.Separable Weil Weil.Local.SepClosed

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {W : Type} [Group W]
local notation "Ω" => SeparableClosure F
local notation "I₀" => Gal(SeparableClosure F/inertiaFixedField F)

/-- The algebraic image test for the local Weil group. Degrees here
are geometric, so a geometric Frobenius lift has degree one. -/
structure IsWeilProjection (p : W →* Gal(SeparableClosure F/F)) : Prop where
  inj : Function.Injective p
  image : p.range = frobenius.toMonoidHom.range.comap (localResidueDegree F Ω).toMonoidHom

namespace IsWeilProjection

theorem canonical (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IsWeilProjection (localProjection F (SeparableClosure F)).toMonoidHom :=
  ⟨projection_injective _, projection_range _⟩

variable {p : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection p)

def equiv : W ≃* localWeilGroup F Ω :=
  ((MonoidHom.ofInjective d.inj).trans
    (MulEquiv.subgroupCongr (d.image.trans (canonical F).image.symm))).trans
      (MonoidHom.ofInjective (canonical F).inj).symm

theorem projection (w : W) : localProjection F Ω (d.equiv w) = p w :=
  MonoidHom.apply_ofInjective_symm (canonical F).inj _

def degree : W →* Multiplicative ℤ := (localDegree F Ω).toMonoidHom.comp d.equiv.toMonoidHom

theorem residue (w : W) : localResidueDegree F Ω (p w) = frobenius (d.degree w) := by
  rw [← d.projection w]
  exact (d.equiv w).property

def φ : W := d.equiv.symm (localGeometricFrobenius F Ω)

theorem lift : d.degree d.φ = Multiplicative.ofAdd 1 := by
  change localDegree F Ω (d.equiv (d.equiv.symm _)) = _
  rw [MulEquiv.apply_symm_apply,localGeometricFrobenius_degree]

/-- Absolute inertia viewed over its fixed field. -/
def overFixed (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : separableInertia F ≃*
    Gal(SeparableClosure F/inertiaFixedField F) :=
  (MulEquiv.subgroupCongr (fixingSubgroup_inertiaFixedField F).symm).trans
    (inertiaFixedField F).fixingSubgroupEquiv

theorem restrict (g : separableInertia F) : ((overFixed F) g).restrictScalars F = g.val := by
  ext x
  rfl

def j : I₀ →* W := d.equiv.symm.toMonoidHom.comp
  ((localInertiaInclusion F Ω).toMonoidHom.comp (overFixed F).symm.toMonoidHom)

theorem projected (g : I₀) : p (d.j g) = g.restrictScalars F := by
  rw [← d.projection]
  change localProjection F Ω (d.equiv (d.equiv.symm _)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (restrict ((overFixed F).symm g)).symm.trans
    (congrArg (fun k : I₀ => k.restrictScalars F) ((overFixed F).apply_symm_apply g))

theorem range (w : W) : d.degree w = 1 ↔ ∃ g, d.j g = w := by
  constructor
  · intro h
    let i : separableInertia F := ⟨_,localProjection_mem_absoluteInertia F Ω (w := d.equiv w) h⟩
    refine ⟨overFixed F i,d.inj ?_⟩
    rw [d.projected,restrict]
    exact d.projection w
  · rintro ⟨g,rfl⟩
    change localDegree F Ω (d.equiv (d.equiv.symm _)) = 1
    rw [MulEquiv.apply_symm_apply]
    rfl

/-- The orbit of a geometric point, followed by any fixed coordinate map,
is locally constant on this inertia group. -/
theorem point {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {Y : Type*} (f : G.affinePoints (CommAlgCat.of F Ω) → Y)
    (x : G.affinePoints (CommAlgCat.of F Ω)) :
    IsLocallyConstant (fun g : I₀ => f (p (d.j g) • x)) := by
  simp only [d.projected]
  exact ((diagram_smul_locallyConstant hG x).comp_continuous
    (BrauerComparison.krullRestrictScalars F (inertiaFixedField F) Ω).continuous).comp f

end IsWeilProjection
end Langlands.Endoscopy.Weighted.WeylCup
