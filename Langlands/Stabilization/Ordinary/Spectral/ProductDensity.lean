import Langlands.Stabilization.Ordinary.Spectral.LevelDensity
import Langlands.Stabilization.Ordinary.Spectral.MixedKernels
import Mathlib.MeasureTheory.Integral.Pi

/-! Matrix coefficient integration on translates of products of local subgroups. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical CompactlySupported
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralFibre CentralDatum.Level KernelRank
attribute [local instance] Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    {X : Type*}

/-- The fibre at `x` is a left translate of the product of the `H v`. -/
structure ProductFibres (L : A.Level) (X : Type*) where
  H : ∀ v : L.V, Subgroup (PlaceGroupPoints F G v.val)
  closed : ∀ v, IsClosed (H v : Set (PlaceGroupPoints F G v.val))
  inside : ∀ y : (∀ v, H v), (fun v => (y v).val) ∈ localDomain L.V A.Z
  sectionAt : X → L.Domain
  dy : ∀ v, Measure (H v)
  [haar : ∀ v, (dy v).IsHaarMeasure]

namespace ProductFibres

attribute [local instance] haar
variable (C : ProductFibres L X)

abbrev Points := ∀ v, C.H v

def point (z : X × C.Points) : L.Domain := C.sectionAt z.1 * ⟨_,C.inside z.2⟩

def localPoint (x : X) (v : L.V) (y : C.H v) := (C.sectionAt x).val v * y.val

omit [LocallyOfFiniteType G.X.hom] in
theorem localPoint_closed (x : X) (v : L.V) : Topology.IsClosedEmbedding (C.localPoint x v) :=
  (Homeomorph.mulLeft ((C.sectionAt x).val v)).isClosedEmbedding.comp
    (C.closed v).isClosedEmbedding_subtypeVal

private theorem sigma (v : L.V) : SigmaFinite (C.dy v) := by
  have : LocallyCompactSpace (C.H v) := (C.closed v).locallyCompactSpace
  have : SecondCountableTopology (C.H v) :=
    TopologicalSpace.Subtype.secondCountableTopology (C.H v : Set (PlaceGroupPoints F G v.val))
  infer_instance

attribute [local instance] sigma

variable {m : L.Measures} {P : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}

/-- Integrate one local factor of a middle kernel against a continuous coefficient. -/
def moment (k : Factors.Index P) (x : X) (v : L.V) (c : C(C.H v, ℂ)) : ℂ :=
  ∫ y, (P v).kernel (k v) (C.localPoint x v y) * c y ∂C.dy v

omit [LocallyOfFiniteType G.X.hom] in
private theorem integrable_moment (k : Factors.Index P) (x : X) (v : L.V) (c : C(C.H v, ℂ)) :
    Integrable (fun y => (P v).kernel (k v) (C.localPoint x v y) * c y) (C.dy v) := by
  have he := C.localPoint_closed x v
  exact ((((P v).kernel (k v)).continuous.comp he.continuous).mul c.continuous).integrable_of_hasCompactSupport
    (((P v).kernel (k v)).hasCompactSupport.comp_isClosedEmbedding he).mul_right

variable (R : Factors.Realization m P) (π : L.Unitary.{0})
    (i k : Factors.Index P) {n : ℕ}

theorem integrate_product (x : X) (w : Fin n → ℂ)
    (c : Fin n → ∀ v : L.V, C(C.H v, ℂ))
    (hc : ∀ᵐ y ∂Measure.pi C.dy,
      (R.level i).density π (C.point (x,y)) = ∑ t, w t * ∏ v, c t v (y v)) :
    (∫ y, LevelKernel.middle R.level k (C.point (x,y)) * (R.level i).density π
        (C.point (x,y)) ∂Measure.pi C.dy) =
      ∑ t, w t * ∏ v, C.moment k x v (c t v) := by
  let a (t : Fin n) (v : L.V) (y : C.H v) :=
    (P v).kernel (k v) (C.localPoint x v y) * c t v y
  have hi (t : Fin n) : Integrable (fun y : C.Points => ∏ v, a t v (y v)) (Measure.pi C.dy) :=
    Integrable.fintype_prod_dep fun v => C.integrable_moment k x v (c t v)
  calc
    _ = ∫ y : C.Points, ∑ t, w t * ∏ v, a t v (y v) ∂Measure.pi C.dy := by
      apply integral_congr_ae
      filter_upwards [hc] with y hy
      rw [R.middle_apply, hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_left_comm]
      simp only [a, Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [integral_finsetSum _ fun t _ => (hi t).const_mul (w t)]
      exact Finset.sum_congr rfl fun t _ => by
        rw [integral_const_mul, integral_fintype_prod_eq_prod (a t)]
        rfl

variable [MeasurableSpace X] {ν : Measure X} [SFinite ν]

/-- A product expansion of the fixed density suffices for all middle kernels. -/
theorem trace_product (hp : MeasurePreserving C.point (ν.prod (Measure.pi C.dy)) m.dg)
    (ht : Traceable m π) (w : X → Fin n → ℂ)
    (c : X → Fin n → ∀ v : L.V, C(C.H v, ℂ))
    (hc : ∀ᵐ x ∂ν, ∀ᵐ y ∂Measure.pi C.dy,
      (R.level i).density π (C.point (x,y)) = ∑ t, w x t * ∏ v, c x t v (y v)) :
    ordinaryTrace m π ht ((R.level i).test (LevelKernel.middle R.level k)) =
      ∫ x, ∑ t, w x t * ∏ v, C.moment k x v (c x t v) ∂ν := by
  rw [(R.level i).trace_fibres π hp ht]
  exact integral_congr_ae (hc.mono fun x hx => C.integrate_product R π i k x (w x) (c x) hx)

end ProductFibres
end Langlands.Stabilization.Ordinary.Spectral
