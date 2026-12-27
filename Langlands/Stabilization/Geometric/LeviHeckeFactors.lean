import Langlands.Stabilization.Geometric.LeviLocalClasses
import Langlands.Stabilization.Geometric.LocalOrbitChart

/-! # Ordinary Hecke factors and local orbital integrals on multiple groups -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.Endoscopy.SimultaneousTransfer Langlands.QuotientIntegration
open MeasureTheory Filter Topology
open scoped Classical CategoryTheory.MonObj ContDiff

universe u w

namespace Langlands.Stabilization.Geometric
namespace GeometricTests

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
  {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
  {K : ArchCompact W V} {p : Place F} {v : V}
  {f g : (M.localGroup p).toMultipleGroup.points → ℂ}

theorem SmoothFactor.zero : SmoothFactor M p 0 := by
  cases p with
  | inl a =>
    exact fun _ _ => ⟨Empty, inferInstance, Empty.elim, fun _ => 0, fun i => i.elim,
      contDiff_const, Eventually.of_forall fun _ => rfl⟩
  | inr a => exact fun _ _ => Eventually.of_forall fun _ => rfl

theorem SmoothFactor.add (hf : SmoothFactor M p f) (hg : SmoothFactor M p g) :
    SmoothFactor M p (f + g) := by
  cases p with
  | inl a =>
    intro i _ x
    obtain ⟨I, hI, c, φ, hc, hφ, he⟩ := hf i x
    obtain ⟨J, hJ, d, ψ, hd, hψ, he'⟩ := hg i x
    refine ⟨I ⊕ J, inferInstance, Sum.elim c d,
      fun z => φ (fun i => z (.inl i)) + ψ (fun j => z (.inr j)), ?_, ?_, ?_⟩
    · rintro (k | k)
      · exact hc k
      · exact hd k
    · have h₁ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : I => z (.inl i)) :=
        contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inl i)
      have h₂ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun j : J => z (.inr j)) :=
        contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inr j)
      exact (hφ.comp h₁).add (hψ.comp h₂)
    · filter_upwards [he, he'] with y hy hy' using congrArg₂ (· + ·) hy hy'
  | inr a =>
    intro i x
    filter_upwards [hf i x, hg i x] with y hy hy' using congrArg₂ (· + ·) hy hy'

theorem SmoothFactor.smul (hf : SmoothFactor M p f) (a : ℂ) :
    SmoothFactor M p (a • f) := by
  cases p with
  | inl b =>
    intro i _ x
    obtain ⟨I, hI, c, φ, hc, hφ, he⟩ := hf i x
    refine ⟨I, hI, c, fun z => a * φ z, hc, contDiff_const.mul hφ, ?_⟩
    filter_upwards [he] with y hy using congrArg (a * ·) hy
  | inr b =>
    intro i x
    filter_upwards [hf i x] with y hy using congrArg (a * ·) hy

/-- The ordinary local function space, including the compact type at
infinity induced by the specified compact in the product. -/
def localHecke (ζ : W.Character) (K : ArchCompact W V) (v : V) :
    Submodule ℂ ((M.localGroup v.val).toMultipleGroup.points → ℂ) where
  carrier := {a | HeckeFactor ζ K v a ∧ ∀ j,
    HasCompactSupportModulo (LocalLeviTests.centralImage W v.val j) (fun x => a ⟨j, x⟩)}
  zero_mem' := ⟨⟨by simp, SmoothFactor.zero,
    fun _ _ => ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩⟩, fun _ => hasCompactSupportModulo_zero⟩
  add_mem' := by
    rintro a b ⟨ha, ca⟩ ⟨hb, cb⟩
    refine ⟨⟨?_, ha.smooth.add hb.smooth, ?_⟩, fun j => (ca j).add (cb j)⟩
    · intro j x z
      rw [Pi.add_apply, ha.central, hb.central, Pi.add_apply, mul_add]
    intro hv j
    obtain ⟨E, hE, he⟩ := ha.compact hv j
    obtain ⟨D, hD, hd⟩ := hb.compact hv j
    exact ⟨E ⊔ D, hE.sup hD, fun q => Submodule.add_mem_sup (he q) (hd q)⟩
  smul_mem' := by
    rintro c a ⟨ha, ca⟩
    refine ⟨⟨?_, ha.smooth.smul c, ?_⟩, fun j => (ca j).smul c⟩
    · intro j x z
      rw [Pi.smul_apply, ha.central, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    intro hv j
    obtain ⟨E, hE, he⟩ := ha.compact hv j
    exact ⟨E, hE, fun q => E.smul_mem c (he q)⟩

theorem localHecke_ordinary (i : M.Index) {a : (M.localGroup v.val).toMultipleGroup.points → ℂ}
    (ha : a ∈ localHecke ζ K v) : OrdinaryFactor ζ K i v (localPart M i v a) :=
  ⟨ha.2 ((M.localization v.val).index i), a, ha.1, fun _ => rfl⟩

variable (ζ K v)

local instance orbitBorel {X : Type*} [Group X] [TopologicalSpace X] (x : X) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id X) x)) := borel _

/-- An orbital argument with its quotient measure on the chosen component. -/
structure FactorOrbit where
  j : (M.localGroup v.val).Index
  x : ((M.localGroup v.val).component j).points
  m : OrbitalLift.QuotientMeasure x
  integrable : ∀ a : localHecke ζ K v, Integrable
    (twistedOrbitFunction (MonoidHom.id _) x (fun y => a.val ⟨j, y⟩)) m.ν

variable {ζ K v}

def FactorOrbit.eval (t : FactorOrbit ζ K v) : localHecke ζ K v →ₗ[ℂ] ℂ where
  toFun a := orbitalIntegral t.x t.m.ν (fun y => a.val ⟨t.j, y⟩)
  map_add' a b := by
    change orbitalIntegral t.x t.m.ν ((fun y => a.val ⟨t.j, y⟩) + (fun y => b.val ⟨t.j, y⟩)) = _
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [twistedOrbitFunction_add]
    exact integral_add (t.integrable a) (t.integrable b)
  map_smul' c a := by
    change orbitalIntegral t.x t.m.ν (c • fun y => a.val ⟨t.j, y⟩) = _
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [twistedOrbitFunction_smul]
    exact integral_smul c _

/-- Local orbital quotient data for an indexed family of conjugacy classes. -/
def factorTests (frame : HaarFrame.{u}) {I : Type w} (t : I → FactorOrbit ζ K v) :
    Tests.{u,w} where
  Test := localHecke ζ K v
  haar := frame
  Index := I
  orbital i := (t i).eval

theorem factorTests_value (frame : HaarFrame.{u}) {I : Type w} (t : I → FactorOrbit ζ K v)
    (i : I) (f : localHecke ζ K v) :
    (factorTests frame t).eval i ((factorTests frame t).classOf f) =
      orbitalIntegral (t i).x (t i).m.ν (fun y => f.val ⟨(t i).j, y⟩) := rfl

end GeometricTests
end Langlands.Stabilization.Geometric
