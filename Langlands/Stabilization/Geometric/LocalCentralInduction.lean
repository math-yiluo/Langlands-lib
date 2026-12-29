import Langlands.Stabilization.Geometric.LocalCentralBasis
import Langlands.Stabilization.Geometric.LocalSourceInterpolation

/-! # Induction of unipotent distributions and central translation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.TranslatedUnipotent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm CentralTranslation
open Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  (laws : DescentLaws.{0})

/-- Taking the constant term on the orbital quotient commutes with compatible
central translations. The ambient and Levi twists may have different origins. -/
theorem constant_pull (L : SourceLevi X M) (H : SourceHeight M)
    {z : centralPoints X.G} {w : centralPoints M.G} (mz : Measures X z) (mw : Measures M w)
    (hw : L.L.chart.i w.val = z.val) (f : X.tests.Q) :
    L.constant laws (invariantMap mz f) = invariantMap mw (L.constant laws f) := by
  apply (orbitalQuotient M.tests).2
  intro p
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine Evaluations.ordinary_separates L H _ ?_ p
  intro q hq
  let r := regular M.α w q
  have hr : L.L.chart.j r.val = z.val * L.L.chart.j q.val := by
    change L.L.chart.j (w.val * q.val) = _
    rw [L.L.origin, L.L.origin q.val, map_mul, hw, mul_assoc]
  have hm : r ∈ L.L.regular := by
    change Nonempty (RegularModel X.α (L.L.chart.j r.val))
    rw [hr]
    exact (regular X.α z (L.L.ambient ⟨q,hq⟩)).property
  change M.tests.eval q _ = 0
  rw [map_sub, sub_eq_zero, L.eval laws ⟨q, hq⟩, invariant_eval, invariant_eval]
  exact (congrArg (fun i => X.tests.eval i f) (show regular X.α z (L.L.ambient ⟨q,hq⟩) =
    L.L.ambient ⟨r, hm⟩ from Subtype.ext hr.symm)).trans (L.eval laws ⟨r, hm⟩ f).symm

/-- A proper Levi with ordinary origin and an induction basis over the identity.
The centre of the ambient group is viewed inside the centre of the Levi. -/
structure InducingLevi (X : SourceSpace F) where
  M : SourceSpace F
  levi : SourceLevi X M
  proper : levi.L.IsProper
  origin : levi.L.z = 1
  lift : centralPoints X.G → centralPoints M.G
  point : ∀ z, levi.L.chart.i (lift z).val = z.val
  untwisted : M.α = Iso.refl M.G
  meas : ∀ w : centralPoints M.G, Measures M w
  H : SourceHeight M
  K : Type
  b : Module.Basis K ℂ (sourceOver M {1})
  par : Set K

namespace InducingLevi

variable (A : InducingLevi X)

/-- Use the same ambient central point to label the lower distribution. -/
def lower : TranslatedUnipotent A.M (centralPoints X.G) A.K where
  lift z := (ofBasis A.meas A.H A.untwisted A.b A.par).lift (A.lift z)
  centre z := A.H.centre (A.H.centralParameter (A.lift z))
  fibre z := A.H.central_fibre A.untwisted (A.lift z)
  basis z := (ofBasis A.meas A.H A.untwisted A.b A.par).basis (A.lift z)
  par := A.par

/-- Induction from a single lower basis vector over the identity. -/
def induced (k : A.K) : Dist X.tests := (A.levi.constant laws).dualMap (A.b k).val

theorem translated (z : centralPoints X.G) (mz : Measures X z) (k : A.K) :
    (A.levi.constant laws).dualMap (A.lower.basis z k).val =
      (invariantMap mz).dualMap (A.induced laws k) := by
  apply LinearMap.ext
  intro f
  change ((ofBasis A.meas A.H A.untwisted A.b A.par).basis (A.lift z) k).val
    (A.levi.constant laws f) = (A.b k).val (A.levi.constant laws (invariantMap mz f))
  rw [ofBasis_apply, constant_pull laws A.levi A.H mz (A.meas (A.lift z)) (A.point z)]

end InducingLevi

variable (meas : ∀ z : centralPoints X.G, Measures X z) (H : SourceHeight X)
  (h : X.α = Iso.refl X.G) {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))
  (par : Set J) {P : Type*} (A : P → InducingLevi X)

/-- Two induction conditions on unipotent distributions at the identity suffice
for all translated parabolic and elliptic labels. -/
def tableOfIdentity
    (covers : ∀ j ∈ par, ∃ p k, k ∉ (A p).par ∧ (b j).val = (A p).induced laws k)
    (induces : ∀ p k, (A p).induced laws k ∈ Submodule.span ℂ ((fun j => (b j).val) '' par)) :
    (ofBasis meas H h b par).InductionTable laws P where
  M p := (A p).M
  levi p := (A p).levi
  proper p := (A p).proper
  K p := (A p).K
  lower p := (A p).lower
  lifts p z := by
    change (A p).levi.L.chart.j ((A p).lift z).val = z.val
    rw [(A p).levi.L.origin, (A p).origin, (A p).point, mul_one]
  covers j hj := by
    obtain ⟨p,k,hk,he⟩ := covers j hj
    refine ⟨p,k,hk,fun z => ?_⟩
    rw [(A p).translated laws z (meas z), ← he]
    apply LinearMap.ext
    intro f
    exact ofBasis_apply meas H h b par z j f
  induces p z k := by
    rw [(A p).translated laws z (meas z)]
    have hs := Submodule.mem_map_of_mem (f := (invariantMap (meas z)).dualMap) (induces p k)
    rw [Submodule.map_span, image_image] at hs
    have he : (fun j => ((ofBasis meas H h b par).basis z j).val) =
        (fun j => (invariantMap (meas z)).dualMap (b j).val) := by
      funext j
      apply LinearMap.ext
      exact ofBasis_apply meas H h b par z j
    rw [he]
    exact hs

end Langlands.Stabilization.Geometric.TranslatedUnipotent
