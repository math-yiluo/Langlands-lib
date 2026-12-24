import Langlands.Stabilization.Ordinary.Spectral.InvariantRadius
import Langlands.TraceFormula.Ordinary.DiscreteAt

/-! Invariant radius distributions on a common level of a global K-group. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry
open scoped Classical NNReal
open Langlands.Global Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  RationalTest.component_affine RationalTest.component_finiteType
  Langlands.TraceFormula.Ordinary.componentAffineHom Langlands.TraceFormula.Ordinary.componentFintype

universe w u v
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}

namespace InvariantRadius

/-- Packaging the base group with the central and level data allows literal
transport of tests between the two presentations of the ambient Levi. -/
structure Presentation (F : Type) [Field F] [NumberField F] where
  group : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine group.X.left]
  central : CentralDatum F group
  level : central.Level

attribute [local instance] Presentation.affine

def Presentation.identify {a b : Presentation F} (h : a = b) :
    a.level.space ≃ₗ[ℂ] b.level.space := by
  subst b
  exact LinearEquiv.refl ℂ _

def component (L : D.Level) (i : G.Index) : Presentation F :=
  ⟨(G.component i).G, (D.component i).A, L.test i⟩

def ambient {S : LeviSystem F} {B : LeviInputs S} (H : B.Level) : Presentation F :=
  ⟨(B.group S.ambient).G, (B.group S.ambient).A, H.atLevi S.ambient⟩

end InvariantRadius

open InvariantRadius
attribute [local instance] Presentation.affine

/-- Data for the invariant recursions on the same component tests as the
discrete expansion. The ambient inclusion agrees with the identity after
transport. Each unrefined trace expansion is required on all Levis. -/
structure InvariantTuple (L : D.Level) where
  levis : G.Index → LeviSystem F
  sameGroup : ∀ i, (levis i).G = (G.component i).G
  inputs : ∀ i, LeviInputs (levis i)
  level : ∀ i, (inputs i).Level
  sameLevel : ∀ i, component L i = ambient (level i)
  sameInclusion : ∀ i, (inputs i).inclusion (levis i).ambient ≫ eqToHom (sameGroup i) =
    eqToHom (congrArg Presentation.group (sameLevel i).symm)
  transforms : ∀ i, (level i).Transforms.{v}
  spectra : ∀ i, (inputs i).Spectra.{u}
  expansion : ∀ i M, ∀ g : ((inputs i).group M).A.D.normOne,
    HasSum (fun a => (spectra i M).terms.J a g) (((inputs i).group M).T.normOneJ g.val)

namespace InvariantTuple

variable {L : D.Level} (I : InvariantTuple.{w,u,v} L)

theorem places (i : G.Index) : (I.level i).V = L.V := by
  rw [← (I.level i).places (I.levis i).ambient, ← L.places i]
  exact congrArg (fun a : Presentation F => a.level.V) (I.sameLevel i).symm

def test (i : G.Index) : L.Tests →ₗ[ℂ] (I.level i).Tests (I.levis i).ambient :=
  (Presentation.identify (I.sameLevel i)).toLinearMap.comp (LinearMap.proj i)

def atRadius (t : ℝ) : L.Tests →ₗ[ℂ] ℂ :=
  ∑ i : G.Index, (form (I.transforms i) (I.spectra i) (I.expansion i) t).comp (I.test i)

def full : L.Tests →ₗ[ℂ] ℂ :=
  ∑ i : G.Index, (total (I.transforms i) (I.spectra i) (I.expansion i)).comp (I.test i)

theorem atRadius_apply (t : ℝ) (f : L.Tests) :
    I.atRadius t f = ∑ i : G.Index, invariantAt (I.transforms i) (I.spectra i) t (I.test i f) := by
  rw [atRadius, LinearMap.sum_apply]
  rfl

theorem full_apply (f : L.Tests) :
    I.full f = ∑ i : G.Index, invariant (I.transforms i) (I.test i f) := by
  rw [full, LinearMap.sum_apply]
  rfl

theorem hasSum_atRadius (f : L.Tests) :
    HasSum (fun t => I.atRadius t f) (I.full f) := by
  simp only [atRadius_apply, full_apply]
  exact hasSum_sum fun i _ => hasSum_invariantAt (I.transforms i) (I.spectra i)
    (I.expansion i) (I.test i f)

def radii : Set ℝ := ⋃ i, centralRadii (I.spectra i)

theorem radii_nonneg : I.radii ⊆ Set.Ici 0 :=
  Set.iUnion_subset fun i => centralRadii_nonneg (I.spectra i)

theorem atRadius_zero {t : ℝ} (ht : t ∉ I.radii) : I.atRadius t = 0 := by
  apply LinearMap.ext
  intro f
  rw [atRadius_apply]
  exact Finset.sum_eq_zero fun i _ => zero_outside (I.transforms i) (I.spectra i) (I.expansion i)
    (fun h => ht (Set.mem_iUnion.mpr ⟨i, h⟩)) (I.levis i).ambient (I.test i f)

theorem hasSum_translate (δ : ℝ) (hs : I.radii ⊆ Set.Ici δ) (f : L.Tests) :
    HasSum (fun t : ℝ≥0 => I.atRadius (t.val + δ) f) (I.full f) := by
  apply shifted (I.hasSum_atRadius f)
  intro t ht
  exact hs (Classical.byContradiction fun h => ht (LinearMap.congr_fun (I.atRadius_zero h) f))

theorem hasSum_nonneg (f : L.Tests) :
    HasSum (fun t : ℝ≥0 => I.atRadius t.val f) (I.full f) := by
  simpa using I.hasSum_translate 0 I.radii_nonneg f

end InvariantTuple
end Langlands.Stabilization.Ordinary.Spectral
