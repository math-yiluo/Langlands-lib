import Langlands.Stabilization.Geometric.UnramifiedOrbitalTest

/-! # Nonvanishing and independence at the added places from quotient measures -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.TraceFormula.Ordinary.RationalTest
open Langlands.QuotientIntegration (LeftQuotient)
open MeasureTheory Topology TopologicalSpace Set
open scoped Classical CategoryTheory.MonObj ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open OrbitalLift PlaceProjection
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable
  GlobalKGroup.pointBorel GlobalKGroup.points_borel GlobalKGroup.points_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {V W : Finset (Place F)}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character}
    {j : G.Indices W} {x : G.ComponentPoints W j}

/-- The actual ordinary orbital integral, with the measure normalization
allowed to vary with the class. -/
structure BoundedOrbital (k : ↥(q.globalKernel.BoundedClasses W))
    (L : finiteHecke ζ W →ₗ[ℂ] ℂ) where
  j : G.Indices W
  x : G.ComponentPoints W j
  mem : (⟨j,x⟩ : G.Points W) ∈ k.val
  m : QuotientMeasure x
  scale : ℂˣ
  converges : ∀ f : finiteHecke ζ W, m.Converges (fun y => f.val ⟨j,y⟩)
  integral : ∀ f : finiteHecke ζ W, L f = (scale : ℂ) * m.eval (fun y => f.val ⟨j,y⟩)

private theorem detect_mass [MeasurableSpace (G.ComponentPoints W j)] [BorelSpace (G.ComponentPoints W j)]
    {ν : Measure (G.ComponentPoints W j)}
    (f : finiteHecke ζ W) (hf : f.val ⟨j,x⟩ = 1)
    (hs : ∀ y g : G.ComponentPoints W j, ∀ z : q.globalKernel.Points W,
      q.globalKernel.embedAt W j z * y = g * y * g⁻¹ → ζ.onPlaces W z = 1)
    (ho : ∀ᵐ y ∂ν, IsConj x y) (hp : ∀ U : Set (G.ComponentPoints W j), IsOpen U → x ∈ U → ν U ≠ 0)
    (hi : Integrable (fun y => f.val ⟨j,y⟩) ν) :
    (ν.withDensityᵥ (fun y => f.val ⟨j,y⟩)).map (fun y => q.projectPoint (W := W) ⟨j,y⟩) ≠ 0 := by
  let U := {y : G.ComponentPoints W j | f.val ⟨j,y⟩ = 1}
  have hu : IsOpen U := (f.property.2.1.isOpen_fiber 1).preimage continuous_sigmaMk
  have hn := hp U hu hf
  have ht : ν U < ∞ :=
    lt_of_le_of_lt (measure_mono (fun y (hy : f.val ⟨j,y⟩ = 1) => by
      change 1 ≤ ‖f.val ⟨j,y⟩‖
      rw [hy,norm_one])) (hi.measure_norm_ge_lt_top zero_lt_one)
  let p (y : G.ComponentPoints W j) := q.projectPoint (W := W) ⟨j,y⟩
  have hm : Measurable p := (q.continuous_projectPoint.comp continuous_sigmaMk).measurable
  have hmU := q.measurable_oneLocus x f
  intro hzero
  have he := DFunLike.congr_fun hzero (q.oneLocus x f)
  rw [VectorMeasure.map_apply _ hm hmU, withDensityᵥ_apply hi (hm hmU),
    ← integral_indicator (hm hmU), zero_apply] at he
  have hh : (∫ y, (p ⁻¹' q.oneLocus x f).indicator (fun a => f.val ⟨j,a⟩) y ∂ν) =
      ∫ y, U.indicator (fun _ => (1 : ℂ)) y ∂ν := by
    apply integral_congr_ae
    filter_upwards [ho] with y hy
    have hy' : y ∈ p ⁻¹' q.oneLocus x f ↔ y ∈ U := q.mem_oneLocus f hs hy
    by_cases hyU : y ∈ U
    · rw [indicator_of_mem (hy'.mpr hyU), indicator_of_mem hyU]
      exact hyU
    · rw [indicator_of_notMem (mt hy'.mp hyU), indicator_of_notMem hyU]
  rw [integral_indicator_const 1 hu.measurableSet] at hh
  have hn' : ν.real U ≠ 0 := (ENNReal.toReal_pos hn ht.ne).ne'
  exact (smul_ne_zero hn' (one_ne_zero : (1 : ℂ) ≠ 0)) (hh.symm.trans he)

namespace BoundedOrbital

variable {q} {k : ↥(q.globalKernel.BoundedClasses W)} {L : finiteHecke ζ W →ₗ[ℂ] ℂ}
    (D : q.BoundedOrbital k L) (hc : ConjugacyMeasureStatement.{u})

include hc in
theorem nonzero (hv : ∀ w, Sum.inl w ∈ V) (hw : ∀ v : W, v.val ∉ V)
    (hζ : ζ.TrivialOnBoundedOutside V)
    (hs : ∀ y g : G.ComponentPoints W D.j, ∀ z : q.globalKernel.Points W,
      q.globalKernel.embedAt W D.j z * y = g * y * g⁻¹ → ζ.onPlaces W z = 1) : L ≠ 0 := by
  let := borel (G.ComponentPoints W D.j)
  let : BorelSpace (G.ComponentPoints W D.j) := ⟨rfl⟩
  let := Q.points_zeroDimensional (W := W) (fun w h => hw ⟨_,h⟩ (hv w))
  obtain ⟨f,hf⟩ := exists_unit_at hv hw hζ D.j D.x
  let g (y : G.ComponentPoints W D.j) := f.val ⟨D.j,y⟩
  let p (y : G.ComponentPoints W D.j) := q.projectPoint (W := W) ⟨D.j,y⟩
  have hp : Measurable p := (q.continuous_projectPoint.comp continuous_sigmaMk).measurable
  have hi : Integrable g D.m.image := by
    let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) D.x))
    apply (D.m.orbit_embedding hc).integrable_map_iff.mpr
    rw [show g ∘ twistedOrbitFunction (MonoidHom.id _) D.x id =
        twistedOrbitFunction (MonoidHom.id _) D.x g from by
          funext y; exact Quotient.inductionOn y (fun _ => rfl)]
    exact D.converges f
  have hpos (U : Set (G.ComponentPoints W D.j)) (hu : IsOpen U) (hx : D.x ∈ U) :
      D.m.image U ≠ 0 := by
    have h := D.m.slice_nonzero (p := id) hc hu ⟨D.x,hx,IsConj.refl _⟩ measurable_id
    intro hz
    apply h
    rw [QuotientMeasure.slice, Measure.restrict_eq_zero.mpr hz, Measure.map_zero]
  intro hL
  apply q.detect_mass f hf hs (D.m.image_orbit hc) hpos hi
  have he (U : Set (Q.Points W)) (hu : IsClopen U) :
      (D.m.image.withDensityᵥ g).map p U = 0 := by
    let t : finiteHecke ζ W := ⟨_,q.cut_mem hu f⟩
    have h := D.integral t
    rw [DFunLike.congr_fun hL t, LinearMap.zero_apply, ← D.m.image_eval hc] at h
    have hm := hu.isOpen.measurableSet
    rw [VectorMeasure.map_apply _ hp hm, withDensityᵥ_apply hi (hp hm), ← integral_indicator (hp hm)]
    exact (mul_eq_zero.mp h.symm).resolve_left (Units.ne_zero _)
  refine VectorMeasure.ext_of_generateFrom {s : Set (Q.Points W) | IsClopen s}
    (fun U hu => he U hu) ?_ ?_ (he univ isClopen_univ)
  · exact BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom
  · intro U hU B hB _
    exact IsClopen.inter hU hB

def evaluation (D : q.BoundedOrbital k L) (hc : ConjugacyMeasureStatement.{u}) :
    OrbitalEvaluation q.projectPoint (q.quotientClass k) L := by
  let := borel (G.ComponentPoints W D.j)
  let : BorelSpace (G.ComponentPoints W D.j) := ⟨rfl⟩
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) D.x))
  let p := twistedOrbitFunction (MonoidHom.id _) D.x id
  let point := fun y => (⟨D.j,p y⟩ : G.Points W)
  have he (f : finiteHecke ζ W) : f.val ∘ point =
      twistedOrbitFunction (MonoidHom.id _) D.x (fun a => f.val ⟨D.j,a⟩) := by
    funext y
    exact Quotient.inductionOn y (fun _ => rfl)
  refine ⟨_,D.m.ν,point,?_,?_,D.scale,?_,?_⟩
  · have hm : Measurable point := continuous_sigmaMk.measurable.comp (D.m.orbit_embedding hc).measurable
    exact q.continuous_projectPoint.measurable.comp hm
  · intro y
    have hx := (q.mem_quotientClass k ⟨D.j,D.x⟩).mpr D.mem
    refine Eq.trans ?_ hx
    change Descent.projectClass q (point y) = Descent.projectClass q (S := W) ⟨D.j,D.x⟩
    apply Descent.projectClass_of_mem_orbit q (H := fun _ => ⊤)
    induction y using Quotient.inductionOn with
    | h a =>
      refine ⟨1,⟨a⁻¹,Subgroup.mem_top _⟩,?_⟩
      rw [map_one,one_mul,MulAut.conj_apply]
      simp only [inv_inv]
      rfl
  · intro f
    rw [he]
    exact D.converges f
  · intro f
    rw [D.integral]
    exact congrArg (fun g => (D.scale : ℂ) * ∫ y, g y ∂D.m.ν) (he f).symm

end BoundedOrbital

/-- Independence for the added-place class integrals in an arbitrary test
space containing the finite Hecke tests. -/
theorem independent_of_quotientMeasure (hc : ConjugacyMeasureStatement.{u})
    (hv : ∀ w, Sum.inl w ∈ V) (hw : ∀ v : W, v.val ∉ V)
    (hζ : ζ.TrivialOnBoundedOutside V)
    (hs : ∀ j, ∀ y g : G.ComponentPoints W j, ∀ z : q.globalKernel.Points W,
      q.globalKernel.embedAt W j z * y = g * y * g⁻¹ → ζ.onPlaces W z = 1)
    {T : Submodule ℂ (G.Points W → ℂ)} (ht : finiteHecke ζ W ≤ T)
    (L : ↥(q.globalKernel.BoundedClasses W) → T →ₗ[ℂ] ℂ)
    (D : ∀ k, q.BoundedOrbital k ((L k).comp (Submodule.inclusion ht))) :
    LinearIndependent ℂ L :=
  q.independent_bounded (fun w h => hw ⟨_,h⟩ (hv w)) ht L
    (fun k => (D k).evaluation hc) (fun k => (D k).nonzero hc hv hw hζ (hs _))

end GlobalCentralExtension
end Langlands.Stabilization.Geometric
