import Langlands.Stabilization.Geometric.LocalAuxiliaryValuation
import Langlands.Stabilization.Geometric.LocalAuxiliaryCompact
import Langlands.Stabilization.Geometric.LocalTransferSupport
import Langlands.Stabilization.Local.TwistedStableHeightProof
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Mathlib.Topology.InductiveDimension.Functions

/-! # Valuation charts on stable semisimple parameters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.Weighted Ordinary.Spectral Additive
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}

/-- The height on the auxiliary group comes from the valuation downstairs. -/
def ofValuation (P : StableFibres Y) (v : P.T → valuationLattice Y.H)
    (loc : IsLocallyConstant v) (fac : ∀ x, (baseValuation Y).height x = v (P.Q.value x)) :
    AuxiliaryHeight Y (valuationLattice Y.H) where
  fibres := P
  chart := projectedValuation Y
  height := v
  loc := loc
  factors x := fac (Y.E.project x)

theorem comparison_ofValuation (P : StableFibres Y) (v : P.T → valuationLattice Y.H)
    (loc : IsLocallyConstant v) (fac : ∀ x, (baseValuation Y).height x = v (P.Q.value x)) :
    (ofValuation P v loc fac).HeightComparison (fullValuation Y) := valuation_comparison Y

theorem FullCentre.compactFibres_valuation (C : FullCentre Y)
    (hc : IsClosed (C.Z : Set (rationalPoints Y.H))) : C.CompactFibres (fullValuation Y) :=
  compact_valuation_fibre Y hc C.central

private theorem unipotent_pow {v : rationalPoints Y.H} (hv : unipotentPoint v) (n : ℕ) :
    unipotentPoint (v ^ n) := by
  intro m ρ
  let A : Matrix (Fin m) (Fin m) F := ρ.rationalMatrix v
  obtain ⟨k, hk⟩ := hv m ρ
  change (A - 1) ^ k = 0 at hk
  have hc : Commute (A - 1) (∑ i ∈ Finset.range n, A ^ i) :=
    (mul_geom_sum A n).trans (geom_sum_mul A n).symm
  rw [map_pow, Units.val_pow_eq_pow_val]
  refine ⟨k, ?_⟩
  change (A ^ n - 1) ^ k = 0
  rw [← mul_geom_sum, hc.mul_pow, hk, zero_mul]

private theorem prod_zeroDim (T V : Type) [TopologicalSpace T] [TopologicalSpace V]
    [ZeroDimensionalSpace T] [ZeroDimensionalSpace V] : ZeroDimensionalSpace (T × V) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine ⟨fun {S} => ⟨fun hS => ?_, ?_⟩⟩
  · rw [nhds_prod_eq] at hS
    obtain ⟨U, hu, W, hw, h⟩ := mem_prod_iff.mp hS
    obtain ⟨u, ⟨cu, xu⟩, su⟩ := (nhds_basis_isClopen x.1).mem_iff.mp hu
    obtain ⟨w, ⟨cw, xw⟩, sw⟩ := (nhds_basis_isClopen x.2).mem_iff.mp hw
    exact ⟨u ×ˢ w, ⟨cu.prod cw, xu, xw⟩, (prod_mono su sw).trans h⟩
  · rintro ⟨s, ⟨hs, hx⟩, h⟩
    exact mem_of_superset (hs.isOpen.mem_nhds hx) h

variable [CharZero F] (P : StableFibres Y) (hθ : Y.θ = Iso.refl Y.H)

include hθ in
theorem valuation_geometric {x y : rationalPoints Y.H} (h : geometricConjugate Y.θ x y) :
    (baseValuation Y).height x = (baseValuation Y).height y := by
  rw [baseValuation, ← ordinaryLogEquiv_height _ hθ, ← ordinaryLogEquiv_height _ hθ,
    (Twisted.twistedStableHeight Y).1 x y h]

include hθ in
private theorem valuation_conj (g x : rationalPoints Y.H) :
    (baseValuation Y).height ((rationalTwist Y.θ).conj g x) = (baseValuation Y).height x :=
  (valuation_geometric hθ (geometricConjugate_conj ⟨1, twistedSpace_conj_one _ _⟩ g)).symm

include P hθ in
/-- All powers of the commuting unipotent factor stay over the same
semisimple class. Finiteness of rational orbits forces zero valuation. -/
theorem valuation_jordan (s : rationalPoints Y.H) (hs : TwistedSemisimple Y.θ s)
    (v : rationalPoints Y.H) (hv : v ∈ (rationalTwist Y.θ).centralizer s)
    (hu : unipotentPoint v) :
    (baseValuation Y).height ((rationalTwist Y.θ).left v s) = (baseValuation Y).height s := by
  let D := baseValuation Y
  obtain ⟨R, hr, cover⟩ := (P.reps (P.Q.value s)).finiteOrbits
  have fin : (range (fun n : ℕ => D.height (v ^ n * s))).Finite := by
    refine (hr.image D.height).subset ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨r, h, g, _, he⟩ := cover (v ^ n * s)
      ⟨s, ⟨hs, rfl⟩, hs, v ^ n, Subgroup.pow_mem _ hv n, unipotent_pow (Y := Y) hu n, rfl⟩
    exact ⟨r, h, (valuation_conj hθ g r).symm.trans (congrArg D.height he)⟩
  have hz : D.linear (ofMul v) = 0 := by
    by_contra hn
    apply fin.not_infinite
    apply infinite_range_of_injective
    intro m n eq
    simp only [height_mul_left, ofMul_pow, map_nsmul, add_right_inj] at eq
    rw [← natCast_zsmul, ← natCast_zsmul] at eq
    exact_mod_cast smul_left_injective ℤ hn eq
  change D.height (v * s) = D.height s
  rw [height_mul_left, hz, add_zero]

include hθ in
theorem valuation_of_parameter_eq {x y : rationalPoints Y.H} (e : P.Q.value x = P.Q.value y) :
    (baseValuation Y).height x = (baseValuation Y).height y := by
  obtain ⟨s, _, hs, v, hv, hu, rfl⟩ := P.jordan.decomposes x
  obtain ⟨t, _, ht, w, hw, hw', rfl⟩ := P.jordan.decomposes y
  rw [P.jordan.constant s hs v hv hu, P.jordan.constant t ht w hw hw'] at e
  rw [valuation_jordan P hθ s hs v hv hu, valuation_jordan P hθ t ht w hw hw']
  exact valuation_geometric hθ ((P.classes s t hs ht).mp e)

private abbrev coordinate (Y : StableSpace F) (x : rationalPoints Y.H) :
    WithDiscreteTopology (valuationLattice Y.H) :=
  WithTopology.toTopology ⊥ ((baseValuation Y).height x)

/-- Stable parameter and discrete valuation, read simultaneously. -/
def valuedPoint (P : StableFibres Y) (x : rationalPoints Y.H) :
    P.T × WithDiscreteTopology (valuationLattice Y.H) :=
  (P.Q.value x, coordinate Y x)

private def withCoordinate (P : StableFibres Y) (hθ : Y.θ = Iso.refl Y.H) :
    StableParameter Y.E (range (valuedPoint P)) where
  value := rangeFactorization (valuedPoint P)
  continuous := (P.Q.continuous.prodMk
    (((baseValuation Y).loc.comp (fun a =>
      WithTopology.toTopology ⊥ ((baseValuation Y).origin + a))).continuous)).rangeFactorization
  stable p q e x := by
    refine Subtype.ext (Prod.ext (P.Q.stable p q e x) ?_)
    exact congrArg (WithTopology.toTopology ⊥)
      ((valuation_conj hθ x _).trans (valuation_geometric hθ (Y.E.geometric_project e)).symm)

/-- Adjoin the discrete valuation coordinate and keep only attained pairs. -/
def valuedFibres (P : StableFibres Y) (hθ : Y.θ = Iso.refl Y.H) : StableFibres Y where
  T := range (valuedPoint P)
  zeroDim := by
    let := prod_zeroDim P.T (WithDiscreteTopology (valuationLattice Y.H))
    infer_instance
  Q := withCoordinate P hθ
  invariant g x := Subtype.ext (Prod.ext (P.invariant g x)
    (congrArg (WithTopology.toTopology ⊥) (valuation_conj hθ g x)))
  jordan := ⟨P.jordan.decomposes, fun s hs v hv hu =>
    Subtype.ext (Prod.ext (P.jordan.constant s hs v hv hu)
      (congrArg (WithTopology.toTopology ⊥) (valuation_jordan P hθ s hs v hv hu)))⟩
  classes s t hs ht := by
    rw [← P.classes s t hs ht]
    exact ⟨congrArg (fun c : range (valuedPoint P) => c.val.1), fun e => Subtype.ext (Prod.ext e
      (congrArg (WithTopology.toTopology ⊥) (valuation_of_parameter_eq P hθ e)))⟩
  reps c := by
    have he : {s | TwistedSemisimple Y.θ s ∧ (withCoordinate P hθ).value s = c} =
        {s | TwistedSemisimple Y.θ s ∧ P.Q.value s = c.val.1} := by
      obtain ⟨x, hx⟩ := rangeFactorization_surjective (f := valuedPoint P) c
      subst c
      ext s
      exact and_congr_right fun _ =>
        ⟨congrArg (fun c : range (valuedPoint P) => c.val.1), fun e => Subtype.ext (Prod.ext e
          (congrArg (WithTopology.toTopology ⊥) (valuation_of_parameter_eq P hθ e)))⟩
    rw [he]
    exact P.reps c.val.1

theorem valuedFibres_surjective : Function.Surjective (valuedFibres P hθ).Q.value :=
  rangeFactorization_surjective

theorem valuedFibres_eq_iff (x y : rationalPoints Y.H) :
    (valuedFibres P hθ).Q.value x = (valuedFibres P hθ).Q.value y ↔
      P.Q.value x = P.Q.value y :=
  ⟨congrArg (fun c : range (valuedPoint P) => c.val.1), fun h => Subtype.ext (Prod.ext h
    (congrArg (WithTopology.toTopology ⊥) (valuation_of_parameter_eq P hθ h)))⟩

theorem valuedFibres_over (x : rationalPoints Y.H) :
    (valuedFibres P hθ).over ((valuedFibres P hθ).Q.value x) = P.over (P.Q.value x) := by
  apply congrArg (stableOver Y)
  ext y
  exact and_congr_right fun _ => valuedFibres_eq_iff P hθ y x

/-- The projected valuation height for an untwisted downstairs group. -/
def valuationHeight (P : StableFibres Y) (hθ : Y.θ = Iso.refl Y.H) :
    AuxiliaryHeight Y (valuationLattice Y.H) :=
  ofValuation (valuedFibres P hθ) (fun c => c.val.2.ofTopology)
    (by
      have loc : IsLocallyConstant
          (Prod.snd : P.T × WithDiscreteTopology (valuationLattice Y.H) → _) :=
        (IsLocallyConstant.iff_continuous _).mpr continuous_snd
      exact (loc.comp WithTopology.ofTopology).comp_continuous continuous_subtype_val)
    (fun _ => rfl)

theorem valuationHeight_comparison :
    (valuationHeight P hθ).HeightComparison (fullValuation Y) :=
  valuation_comparison Y

theorem valuationHeight_near (c : (valuedFibres P hθ).T) :
    regularNear Y.tests (valuationHeight P hθ).parameter.index {c} ≤
      regularNear Y.tests (stableTests Y.s P.Q).index {c.val.1} := by
  unfold regularNear
  erw [nhdsSet_singleton, nhdsSet_singleton]
  have ht := (continuous_subtype_val (p := fun a => a ∈ range (valuedPoint P))).fst.tendsto c
  have h := Filter.comap_mono (m := (valuationHeight P hθ).parameter.index) ht.le_comap
  erw [comap_comap] at h
  exact h

/-- Passing to the discrete valuation coordinate preserves the local
finiteness assumption used for interpolation. -/
theorem valuationHeight_finite (fin : ∀ c : P.T, FiniteDimensional ℂ
    (LocalTests Y.tests (regularNear Y.tests (stableTests Y.s P.Q).index {c})))
    (c : (valuedFibres P hθ).T) : FiniteDimensional ℂ
      (LocalTests Y.tests (regularNear Y.tests (valuationHeight P hθ).parameter.index {c})) := by
  let := fin c.val.1
  have h : vanishing Y.tests (regularNear Y.tests (stableTests Y.s P.Q).index {c.val.1}) ≤
      vanishing Y.tests (regularNear Y.tests (valuationHeight P hθ).parameter.index {c}) :=
    fun _ he => Filter.Eventually.filter_mono (valuationHeight_near P hθ c) he
  exact FiniteDimensional.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

variable {M : SourceSpace F} {e : LocalWeightedDatum M (WeilAt F)}
  {S : StableClassParameter M} {Q : StableFibres e.Y}

/-- Pull the norm map back along the first projection. -/
def valuationTransfer (n : TransferParameters e S Q) (h : e.Y.θ = Iso.refl e.Y.H) :
    TransferParameters e S (valuedFibres Q h) where
  norm c := n.norm c.val.1
  continuous := n.continuous.comp continuous_subtype_val.fst
  matching := n.matching

theorem valuationTransfer_height_iff (n : TransferParameters e S Q)
    (h : e.Y.θ = Iso.refl e.Y.H) {A : Type*} (project : valuationLattice e.Y.H → A)
    (source : S.T → A) :
    (∀ c, project ((valuationHeight Q h).height c) = source ((valuationTransfer n h).norm c)) ↔
      ∀ x, project ((baseValuation e.Y).height x) = source (n.norm (Q.Q.value x)) := by
  refine ⟨fun a x => a ((valuedFibres Q h).Q.value x), fun a c => ?_⟩
  obtain ⟨x, rfl⟩ := valuedFibres_surjective Q h c
  exact a x

end Langlands.Stabilization.Geometric.AuxiliaryHeight
