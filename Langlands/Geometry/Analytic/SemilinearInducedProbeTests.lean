import Langlands.Geometry.Analytic.ClopenBoundedPullback
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeTest
import Langlands.Geometry.Analytic.SemilinearInducedProbePartition

/-! # Recombining function tests on the clopen coset pieces of a probe -/

noncomputable section

open CategoryTheory Opposite Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor)
open PresentedAffinoidAlgebra

variable {K : CompleteUltrametricField.{u}} {G : Type z} [Group G] (H : Subgroup G)
  (X : K.CompatibleAnalyticCategory.{u, max z v}) (χ : G →* Aut (op K))
  (ρ : H →* Aut (withField.{u, max z v} K X))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)
  (U : SemilinearAffinoidProbe (space.{u, v, z} H X χ))

local notation "q" => probeCoset H X χ U

variable (g : G) (a : withField K (localizationFunctor.obj U.atlas) ⟶
    withField K (localizationFunctor.obj U.atlas))
  (ha : a ≫ U.arrow = U.arrow ≫ actionMap H X χ ρ hχ g)

include ha in
/-- The greatest-chart spectral map of a restricted operator acts on the
labels by the corresponding coset translation. -/
theorem probeCoset_boundedPullback (x : BanachSpectrum U.algebra) :
    q (BanachSpectrum.comap (U.boundedPullback a) x) = g • q x := by
  let p := U.atlas.presentation.atlas.chart U.chart
  have ha' := congrArg (fun f => underlyingSpaceFunctor.map f) ha
  rw [Functor.map_comp, Functor.map_comp] at ha'
  have hpoint : underlyingMap U.arrow (underlyingMap a (p x)) =
      underlyingMap (actionMap H X χ ρ hχ g) (underlyingMap U.arrow (p x)) :=
    congrArg (fun f : _ ⟶ underlyingSpaceFunctor.obj (space.{u, v, z} H X χ) => f (p x)) ha'
  change pointCoset H X χ (underlyingMap U.arrow (p (BanachSpectrum.comap (U.boundedPullback a) x))) =
    g • pointCoset H X χ (underlyingMap U.arrow (p x))
  rw [show p (BanachSpectrum.comap (U.boundedPullback a) x) = underlyingMap a (p x) from
      U.boundedPullback_chart a x, hpoint, pointCoset_actionMap]

variable (c : G ⧸ H) (hc : g • c = c)

include hc ha in
private theorem mapsTo_probeCosetFiber :
    MapsTo (BanachSpectrum.comap (U.boundedPullback a)) {x | q x = c} {x | q x = c} := by
  intro x hx
  change q x = c at hx
  change q (BanachSpectrum.comap (U.boundedPullback a) x) = c
  rw [probeCoset_boundedPullback H X χ ρ hχ U g a ha, hx, hc]

local notation "D" => clopenFiberChart (K := K.carrier) q c

/-- The full bounded pullback on the clopen fibre of a fixed coset label. -/
def probeCosetPullback : BoundedRingHom (D).algebra (D).algebra :=
  boundedClopenPullback ((q).isLocallyConstant.isClopen_fiber c)
    ((q).isLocallyConstant.isClopen_fiber c) (U.boundedPullback a)
    (mapsTo_probeCosetFiber H X χ ρ hχ U g a ha c hc)

omit hc in
/-- When every active label is fixed, the spectral bound on the probe is
equivalent to the bounds on the full clopen piece algebras. -/
theorem spectralBound_boundedPullback_iff_probeCosets
    (hfix : ∀ c ∈ range q, g • c = c) (s : U.algebra) (ε : ℝ) :
    (∀ x : BanachSpectrum U.algebra, x (U.boundedPullback a s - s) ≤ ε) ↔
      ∀ (d : G ⧸ H) (hd : d ∈ range q),
        let A := clopenFiberChart (K := K.carrier) q d
        ∀ x : BanachSpectrum A.algebra,
          x (probeCosetPullback H X χ ρ hχ U g a ha d (hfix d hd) (A.baseMap s) - A.baseMap s) ≤ ε := by
  have hlocal (d : G ⧸ H) (hd : d ∈ range q) :=
    spectralBound_clopen_iff ((q).isLocallyConstant.isClopen_fiber d)
      ((q).isLocallyConstant.isClopen_fiber d) (U.boundedPullback a)
      (mapsTo_probeCosetFiber H X χ ρ hχ U g a ha d (hfix d hd)) s s ε
  constructor
  · intro h d hd
    exact (hlocal d hd).mp (fun x _ => h x)
  · intro h x
    let d := q x
    have hd : d ∈ range q := mem_range_self x
    exact (hlocal d hd).mpr (h d hd) x rfl

end Langlands.Analytic.SpaceOverField.SemilinearInduction
