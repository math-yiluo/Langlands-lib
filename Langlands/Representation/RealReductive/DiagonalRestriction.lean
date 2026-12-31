import Langlands.Representation.RealReductive.DiagonalParameter
import Langlands.Representation.RealReductive.CompactCorootConj

/-! # Restricting a parameter to the diagonal compact Cartan -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.DiagonalCartan
open Langlands.Algebra.HarishChandra Zuckerman

section Restriction
variable {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {K : LieSubalgebra ℂ L} {j : Q →ₗ⁅ℂ⁆ L} (P : DiagonalCartan j H K)

/-- Restrict an ambient Cartan weight to the diagonal copy of the smaller Cartan. -/
def restrictWeight (Λ : Module.Dual ℂ K) : Module.Dual ℂ H :=
  (Λ.comp P.T.symm.toLinearMap).comp (LinearMap.id.prod LinearMap.id)

theorem restrictWeight_apply (Λ : Module.Dual ℂ K) (x : H) :
    P.restrictWeight Λ x = Λ (P.T.symm (x,x)) := rfl

/-- The real part of the parameter is equally divided between the factors
at any coroot on which its anti-diagonal restriction is purely imaginary. -/
theorem restrictWeight_half (Λ : Module.Dual ℂ K) (x : H)
    (hz : (Λ (P.T.symm (x,-x))).re = 0) :
    (Λ (P.T.symm (x,0))).re = (P.restrictWeight Λ x).re / 2 ∧
    (Λ (P.T.symm (0,x))).re = (P.restrictWeight Λ x).re / 2 := by
  rw [show (x,-x) = (x,(0 : H)) - (0,x) by ext <;> simp,
    map_sub,map_sub,Complex.sub_re] at hz
  rw [restrictWeight_apply,show (x,x) = (x,(0 : H)) + (0,x) by ext <;> simp,
    map_add,map_add,Complex.add_re]
  constructor <;> linarith

end Restriction

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {H : LieSubalgebra ℂ R.kAlgebra} {K : LieSubalgebra ℂ R.complexLieAlgebra}
  (P : DiagonalCartan R.kAlgebra.incl H K)

/-- The anti-diagonal condition on imaginary compact elements suffices at every coroot. -/
theorem restrictWeight_coroot (hH : IsSplitCartan H) (hb : ∀ t : H, compactConj R t ∈ H)
    {Λ : Module.Dual ℂ K} (hz : ∀ h : H, compactConj R h.val = -h.val →
      (Λ (P.T.symm (h,-h))).re = 0) (i : ReflectionRoot H) :
    (Λ (P.T.symm (i.coroot,0))).re = (P.restrictWeight Λ i.coroot).re / 2 ∧
    (Λ (P.T.symm (0,i.coroot))).re = (P.restrictWeight Λ i.coroot).re / 2 :=
  P.restrictWeight_half Λ i.coroot (hz _ (compactConj_coroot R hH hb i))

end Langlands.RealReductive.VoganLieResolution.DiagonalCartan
