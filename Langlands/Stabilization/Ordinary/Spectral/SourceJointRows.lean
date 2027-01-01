import Langlands.Stabilization.Geometric.UnipotentHaarPlaces
import Langlands.Stabilization.Geometric.StableProjectionSpace

/-! # Regular stable rows with independent finite projections and one infinite block -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open GeometricTests OrbitalLift Langlands.TraceFormula.Ordinary.RationalTest RegularOrbit
open LeviMeasuredPlaces
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {W : GlobalCentralTorus G}
  {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}
  {L : LeviMeasuredPlaces.{0,0} ζ K} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- One coherent system of ordinary representatives for each *local*
stable projection, usable in every global class where it occurs. -/
structure ProjectionLifts (L : LeviMeasuredPlaces.{0,0} ζ K) where
  index : ∀ (i : V) (s : StableProjection ζ V i), ↥s.val → (L.places.tests i).Index
  mem : ∀ i s a, (⟨(L.argument i (index i s a)).j, (L.argument i (index i s a)).y⟩ :
    (G.localGroup i.val).toMultipleGroup.points) ∈ a.val
  coherent : ∀ i s a b,
    let u := L.argument i (index i s a)
    let v := L.argument i (index i s b)
    (G.localGroup i.val).toMultipleGroup.GeometricallyConjugate
      (i := u.j) (j := v.j) u.y v.y

namespace ProjectionLifts

theorem exists_of_covers (h : L.CoversRegular) (N : D.RegularNormalization) :
    Nonempty (ProjectionLifts L) := by
  have hs (i : V) (s : StableProjection ζ V i) :
      ∃ k : ↥s.val → (L.places.tests i).Index,
      (∀ a, (⟨(L.argument i (k a)).j,(L.argument i (k a)).y⟩ :
        (G.localGroup i.val).toMultipleGroup.points) ∈ a.val) ∧
      ∀ a b, (G.localGroup i.val).toMultipleGroup.GeometricallyConjugate
        (i := (L.argument i (k a)).j) (j := (L.argument i (k b)).j)
        (L.argument i (k a)).y (L.argument i (k b)).y := by
    obtain ⟨_,δ,rfl⟩ := s
    obtain ⟨A,ha⟩ := FactorChoice.coherent_exists h (N.lifts δ)
    exact ⟨A.index i, A.mem i, ha i⟩
  choose k hk hc using hs
  exact ⟨⟨k, hk, hc⟩⟩

variable (C : ProjectionLifts L) (δ : ζ.RegularStableClass V)

def choice : L.FactorChoice δ where
  index i := C.index i (componentsOf δ i)
  mem i := C.mem i (componentsOf δ i)

theorem choice_coherent : (C.choice δ).Coherent := fun i => C.coherent i (componentsOf δ i)

/-- When all infinite places are present every infinite pattern occurs. -/
def allInfinite (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    InfinitePatterns δ ≃ InfinitePart δ :=
  Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, by
    intro a
    obtain ⟨c,hc⟩ := δ.nonempty
    let b := (splitPlaces δ (project δ ⟨c,hc⟩)).1
    let p := (splitPlaces δ).symm (b,a)
    exact ⟨⟨a, ⟨⟨p, admissible hV δ p⟩, congrArg Prod.snd ((splitPlaces δ).apply_symm_apply (b,a))⟩⟩,
      rfl⟩⟩

abbrev FiniteSlot (V : Finset (Place F)) := {i : V // i.val.isRight}
abbrev InfiniteSlot (V : Finset (Place F)) := {i : V // ¬ i.val.isRight}

def localValue (i : V) (s : StableProjection ζ V i) (x : (L.places.tests i).Test) : ℂ :=
  ∑ a : ↥s.val, (L.places.tests i).orbital (C.index i s a) x

variable {f g : L.fullSpace} (J : L.JointTest f) (s : ∀ i, StableProjection ζ V i)

def infiniteValue (r : ∀ i : InfiniteSlot V, StableProjection ζ V i.val) : ℂ :=
  ∑ a : ∀ i, ↥(r i).val, J.infiniteIntegral (fun i => C.index i.val (r i) (a i))

def value : ℂ :=
  (∏ i : FiniteSlot V, C.localValue i.val (s i.val) (J.finite i)) *
    C.infiniteValue J (fun i => s i.val)

theorem sum_eq (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    ∑ p, (J.integrals (C.choice δ)).product p = C.value J (componentsOf δ) := by
  rw [Factors.sum_product, value]
  congr 1
  exact Fintype.sum_equiv (allInfinite δ hV) _ _ (fun _ => rfl)

/-- Everything in a row except the chosen finite factor. -/
def complementary (v : FiniteSlot V) : ℂ :=
  (∏ i ∈ Finset.univ.erase v, C.localValue i.val (s i.val) (J.finite i)) *
    C.infiniteValue J (fun i => s i.val)

theorem split_value (v : FiniteSlot V) : C.value J s =
    C.localValue v.val (s v.val) (J.finite v) * C.complementary J s v := by
  rw [value, complementary, ← mul_assoc, Finset.mul_prod_erase _
    (fun i : FiniteSlot V => C.localValue i.val (s i.val) (J.finite i)) (Finset.mem_univ v)]

/-- The complement is unchanged by replacing both the test and the
stable projection at the chosen finite place. -/
theorem complementary_eq {J' : L.JointTest g} {r : ∀ i, StableProjection ζ V i}
    (v : FiniteSlot V) (hf : ∀ i, i ≠ v → J.finite i = J'.finite i) (hj : J.joint = J'.joint)
    (hs : ∀ i, i ≠ v.val → s i = r i) :
    C.complementary J s v = C.complementary J' r v := by
  unfold complementary
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h := (Finset.mem_erase.mp hi).1
    rw [hf i h, hs i.val (fun he => h (Subtype.ext he))]
  · have he : (fun i : InfiniteSlot V => s i.val) = fun i : InfiniteSlot V => r i.val := by
      funext i
      exact hs i.val fun hi => i.property (hi.symm ▸ v.property)
    rw [he]
    simp only [infiniteValue, JointTest.infiniteIntegral, hj]

variable {P : HaarFamily W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
  {N : D.RegularNormalization}

/-- The scalar converting the product of local sums and the joint
infinite sum to the stable basis row is independent of the test. -/
theorem regular_value (C : ProjectionLifts (P.measuredPlaces K frame hζ)) (hw : P.OnLifts N) :
    ∃ r : ℂˣ, ∀ (f : (P.measuredPlaces K frame hζ).fullSpace)
      (J : (P.measuredPlaces K frame hζ).JointTest f)
      (hf : (P.measuredPlaces K frame hζ).restrictHeight f ∈ T.space),
      C.value J (componentsOf δ) = (r : ℂ) * D.regularStableSum δ ⟨_,hf⟩ := by
  obtain ⟨r,hr⟩ := HaarFamily.regular_sum hw (C.choice δ) (C.choice_coherent δ)
  exact ⟨r, fun f J hf => (C.sum_eq δ J T.arch).symm.trans (hr f J hf)⟩

end ProjectionLifts
end Langlands.Stabilization.Ordinary.Spectral
