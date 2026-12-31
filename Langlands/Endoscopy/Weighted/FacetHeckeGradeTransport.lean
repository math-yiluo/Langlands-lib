import Langlands.Endoscopy.Weighted.FacetHeckeRayFactor
import Langlands.Endoscopy.Weighted.FacetHeckeFactor
import Langlands.Endoscopy.Weighted.FacetImageMatch
import Langlands.Endoscopy.Weighted.FacetGradeKernelDisplacement

/-! # The geometric grade kernel and its transport under conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 15000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {v z v₀ p : ToralPoint D ℚ} {W : Words I} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

namespace Chart

/-- The geometric kernel is transported even between different positions. -/
theorem Carries.conjugate_gradeKernel (f : C.Coordinates)
    (hv : ∀ d, (f.leading v d).range = t.grade v d)
    (hz : ∀ d, (f.leading z d).range = t.grade z d)
    {x g : rationalPoints C.G} (hx : C.Carries v z x) (hg : g ∈ f.gradeKernel hv) :
    x * g * x⁻¹ ∈ f.gradeKernel hz := by
  rw [Displacement.mem_iff (f := f) hv g] at hg
  rw [Displacement.mem_iff (f := f) hz (x * g * x⁻¹)]
  refine ⟨hx.conjugate_fixer hg.1, fun d X hX => ?_⟩
  have hu := (hx.symm.smul_mem_lattice_iff f d X).mpr hX
  have h := (hx.smul_mem_strict_iff f d _).mpr (hg.2 d _ hu)
  rwa [rationalAdjoint_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at h

end Chart

namespace Inherited

omit [FiniteDimensional ℝ V] in
/-- The kernel defined by an inherited residual group is exactly the kernel
of the intrinsic permutation action on the leading terms. -/
theorem At.gradeKernel_eq_coordinates (U : Y.At Z) (hv : t.Position v) :
    U.gradeKernel = Y.f.gradeKernel (fun d => Y.realizes.leading_range d hv Y.f) := by
  let hr := fun d => Y.realizes.leading_range d hv Y.f
  have hperm (g : U.compact.K) (g' : Y.C.fixer v) (hg : g.val = g'.val) :
      U.gradePerm g = Y.f.gradePerm hr g' := by
    funext d
    apply Equiv.ext
    intro a
    obtain ⟨X, hX⟩ := (hr d).ge a.property
    have e : Y.f.reduce v d t (hr d).le X = a := Subtype.ext hX
    rw [← e, Y.f.gradePerm_reduce]
    apply Subtype.ext
    have hlead := (U.gradedTranslation g).leading d X (Y.f.reduce v d t (hr d).le X) rfl
    exact hlead.symm.trans (congrArg (Y.f.leading v d) (Subtype.ext (by
      change g.val • X.val = g'.val • X.val
      rw [hg])))
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    let g' : Y.C.fixer v := ⟨g.val, (U.full _).mp g.property⟩
    exact ⟨g', MonoidHom.mem_ker.mpr ((hperm g g' rfl).symm.trans (MonoidHom.mem_ker.mp hg)), rfl⟩
  · rintro _ ⟨g', hg', rfl⟩
    let g : U.compact.K := ⟨g'.val, (U.full _).mpr g'.property⟩
    exact ⟨g, MonoidHom.mem_ker.mpr ((hperm g g' rfl).trans (MonoidHom.mem_ker.mp hg')), rfl⟩

omit [FiniteDimensional ℝ V] in
/-- Use the finite image of the full point fixer to equip an arbitrary
position with a residual group, in particular the base position. -/
theorem exists_grade_model (Y : Inherited t S W v₀ e P)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N) (hv : t.Position v) :
    ∃ Z : Residual t v, Nonempty (Y.At Z) := by
  obtain ⟨ho, hc⟩ := fullFixerTopology hN hD Y.words Y.realizes hv
  have hk := kernelOpen hN hD Y.words Y.realizes hv Y.f
  let hr := fun d => Y.realizes.leading_range d hv Y.f
  let H := (Y.f.gradePerm hr).range
  let : Finite H := Y.f.finite_gradePerm_range hr hc hk
  have hadd : ∀ g ∈ H, ∀ d (z w : t.grade v d), g d (z + w) = g d z + g d w := by
    rintro _ ⟨g, rfl⟩ d z w
    exact Y.f.gradePerm_add hr g d z w
  let M := Y.f.reductionOfRange hr H hadd rfl hk
  exact ⟨Residual.ofPerm H hadd, ⟨⟨M.toCompact ho hc hr, fun g => Y.C.mem_fixer v g⟩⟩⟩

omit [FiniteDimensional ℝ V] in
/-- The intrinsic grade kernel at the base point fixes every incident
alcove, even without a specified residual group at that point. -/
theorem coordinate_kernel_le_alcoveFixer (Y : Inherited t S W v₀ e P)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (h₀ : t.Position v₀) (hp : t.Regular p) (hc : t.InClosure v₀ p) :
    Y.f.gradeKernel (fun d => Y.realizes.leading_range d h₀ Y.f) ≤ Y.C.alcoveFixer t p := by
  obtain ⟨Z, ⟨U⟩⟩ := Y.exists_grade_model hN hD h₀
  rw [← U.gradeKernel_eq_coordinates h₀]
  exact U.gradeKernel_le_alcoveFixer fun g => (U.red_mem_borel_iff hN hD h₀ hp hc g).mp

end Inherited
end Langlands.Endoscopy.Weighted.Facet
