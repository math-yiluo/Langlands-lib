import Langlands.Stabilization.Ordinary.Local.KOrbitalLeviPassage
import Langlands.Endoscopy.GeometricTransfer.KChamberDecomposition

/-! # Finite samples of common regular directions on a real Levi -/

noncomputable section
open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open Langlands.Stabilization.Local.WeightedReal
open scoped TensorProduct ContDiff SimultaneousTransfer.PointInstances Transfer.Archimedean
  ArchOrbital.Chamber

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

variable {K : MW.KSpace} {L : MW.KLeviSpace K} {B : ∀ i, L.Cover i}
  (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace) (s : kEquiIndex L)

/-- The ray approaches the rational fibre within the specified component
through Levi points which are also regular in the ambient space. -/
def kLeviRay (q : (invariant C).Ray) : Prop :=
  letI := (C s.1).affine
  letI := (C s.1).finiteType
  ∀ V ∈ 𝓝ˢ (overSemisimple (R.toKSpace.θ s.1) (part (kEquiOrbit R s) s.1) :
    Set (C s.1).orbital.X), ∀ᶠ t in 𝓝[>] (0 : ℝ),
    q.point t ∈ kCommonRegular R ∧
    ∃ p : Regular (R.toKSpace.θ s.1), q.point t = ⟨s.1, p⟩ ∧ p.val ∈ V

/-- Each chamber contains an open patch of suitable directions. -/
def kLeviPatches (T : ArchOrbital.Chamber.Presentation (invariant C) (locus (kEquiOrbit R s))) :
    Prop :=
  ∀ j : T.D, ∃ U : Set (T.charts j).E, IsOpen U ∧ U.Nonempty ∧
    ∀ v ∈ U, ∃ hv : v ∈ (T.charts j).Ω, kLeviRay R C s ((T.charts j).ray ⟨v, hv⟩)

variable (P : ℕ → Finset (invariant C).Ray)

/-- Choose extensions separately at the selected order and ray. -/
def kRayExtensions (v : (Σ i, Regular (R.toKSpace.θ i)) → ℂ)
    (g : (Σ n, ↥(P n)) → ℝ → ℂ) : Prop :=
  ∀ a, ContDiffAt ℝ ∞ (g a) 0 ∧
    g a =ᶠ[𝓝[>] (0 : ℝ)] fun t => v (a.2.val.point t)

/-- One finite formula, valid for all locally represented functionals
and every choice of extensions of their common regular data. -/
def kRayFormula (d : geomOver C (kEquiOrbit R s)) (c : (Σ n, ↥(P n)) →₀ ℂ) : Prop :=
  ∀ F v, kEquiLocal R C F → kCommonData R C F v →
    (∃ g, kRayExtensions R C P v g) ∧
    ∀ g, kRayExtensions R C P v g → ∀ m : DualMes C,
      F (kGeomInclude C (kEquiOrbit R) s (d ⊗ₜ[ℂ] m)) =
        m (vector C) * (∑ a ∈ c.support, c a * RayJet.coeff (g a) a.1)

/-- A chamber presentation gives finite sampling in every order, with
no separate hypothesis that flatness detects the zero local germ. -/
def KOrbitalChambersStatement : Prop :=
  ∀ (K : MW.KSpace) (L : MW.KLeviSpace K) (B : ∀ i, L.Cover i)
    (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace),
    (∀ i : L.support, FiniteGeometricOuterOrder (K.θ i.val)) →
    ∀ (s : kEquiIndex L)
      (T : ArchOrbital.Chamber.Presentation (invariant C) (locus (kEquiOrbit R s))),
      kLeviPatches R C s T →
      ∃ P : ℕ → Finset (invariant C).Ray,
        (∀ n, ∀ q ∈ P n, kLeviRay R C s q) ∧
        (∀ x : KOrbital.I C, (∀ n, ∀ q ∈ P n, q.read n x = 0) →
          x ∈ (invariant C).germKernel (locus (kEquiOrbit R s))) ∧
        (∀ d : geomOver C (kEquiOrbit R s), ∃ c, kRayFormula R C s P d c) ∧
        ∀ F G v u, kEquiLocal R C F → kEquiLocal R C G →
          kCommonData R C F v → kCommonData R C G u →
          (∀ n, ∀ q ∈ P n, kRightFlat (fun t => v (q.point t) - u (q.point t))) →
          F.comp (kGeomInclude C (kEquiOrbit R) s) = G.comp (kGeomInclude C (kEquiOrbit R) s)

end Langlands.Stabilization.Ordinary.Local
