import Langlands.Stabilization.Geometric.LeviRegularFactors
import Langlands.Stabilization.Geometric.RegularOrbitLevels
import Langlands.Stabilization.Geometric.LeviHeightRows

/-! Constructing the local rows of regular stable sums. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

namespace FactorChoice
variable {δ : ζ.RegularStableClass V} (A : D.FactorChoice δ)
    (r : ∀ i, ↥(factors δ i) → ℂˣ)

include hV in
theorem injective (i : V) : Function.Injective (A.index i) := by
  intro a b hab
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp a.property
  obtain ⟨d,_,hd⟩ := Finset.mem_image.mp b.property
  have ha := A.mem i a
  have hb := A.mem i b
  rw [← hc, hab] at ha
  rw [← hd] at hb
  exact Subtype.ext (hc.symm.trans ((projection_eq_of_mem hV i ha hb).trans hd))

def row (i : V) : (D.places.tests i).Index →₀ ℂ :=
  ∑ a : ↥(factors δ i), Finsupp.single (A.index i a) (r i a : ℂ)⁻¹

include hV in
theorem row_index (i : V) (a : ↥(factors δ i)) :
    A.row r i (A.index i a) = (r i a : ℂ)⁻¹ := by
  rw [row, Finset.sum_apply', Finset.sum_eq_single a]
  · exact Finsupp.single_eq_same
  · exact fun b _ h => Finsupp.single_eq_of_ne (fun e => h ((A.injective hV i e).symm))
  · simp

include hV in
theorem mem_support (i : V) (q : (D.places.tests i).Index) :
    q ∈ (A.row r i).support ↔ ∃ a, A.index i a = q := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    rw [row, Finset.sum_apply']
    exact Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne (fun he => hn ⟨a,he.symm⟩)
  · rintro ⟨a,rfl⟩
    rw [A.row_index hV]
    exact inv_ne_zero (Units.ne_zero _)

theorem represents (i : V) (a : ↥(factors δ i)) :
    ∃ c ∈ δ.orbits, ∃ x ∈ c.val, atPlace i x =
      (⟨(D.argument i (A.index i a)).j, (D.argument i (A.index i a)).y⟩ :
        (M.localGroup i.val).toMultipleGroup.points) := by
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp a.property
  have ha := A.mem i a
  rw [← he] at ha
  exact ⟨c,hc,ha⟩

end FactorChoice

variable (C : ∀ δ, D.FactorChoice δ)
    (r : ∀ (δ : ζ.RegularStableClass V) (i : V), ↥(factors δ i) → ℂˣ)

/-- The row for a global stable label at a single place. -/
def regularRows (i : V) (δ : ζ.RegularStableClass V) := (C δ).row (r δ) i

include hV in
theorem regularRows_stable (i : V) :
    D.StableSupport (I := fun _ => ζ.RegularStableClass V) (regularRows C r) i := by
  intro δ a ha b hb
  obtain ⟨u,rfl⟩ := ((C δ).mem_support hV (r δ) i a).mp ha
  obtain ⟨v,rfl⟩ := ((C δ).mem_support hV (r δ) i b).mp hb
  obtain ⟨c,hc,x,hx,ex⟩ := (C δ).represents i u
  obtain ⟨d,hd,y,hy,ey⟩ := (C δ).represents i v
  let P (a b : (M.localGroup i.val).toMultipleGroup.points) :=
    ∃ z : W.LocalPoints i.val, (M.localGroup i.val).toMultipleGroup.GeometricallyConjugate
      (i := b.1) (j := a.1) b.2
      (rationalPoints.map ((W.localTorus i.val).embed a.1) z * a.2)
  exact (congrArg₂ P ex ey).mp (δ.related d hd y hy c hc x hx i)

variable (δ : ζ.RegularStableClass V)

include hV in
theorem regularRows_domain :
    D.RowInDomain (I := fun _ => ζ.RegularStableClass V) (regularRows C r) (fun _ => δ) ↔
      ∀ p : Box δ, RegularOrbit.Admissible δ p := by
  constructor
  · intro h p
    apply ((C δ).admissible_indices hV p).mpr
    apply h
    exact Fintype.mem_piFinset.mpr fun i =>
      ((C δ).mem_support hV (r δ) i _).mpr ⟨p i,rfl⟩
  · intro h q hq
    choose p hp using fun i => ((C δ).mem_support hV (r δ) i (q i)).mp
      (Fintype.mem_piFinset.mp hq i)
    have he : (C δ).indices p = q := funext hp
    rw [← he]
    exact ((C δ).admissible_indices hV p).mp (h p)

include hV in
theorem tensor_regularRows (z : (∀ i, (D.places.tests i).Index) → ℂ) :
    tensorRows (Y := fun _ => ζ.RegularStableClass V) (regularRows C r) z (fun _ => δ) =
      ∑ p : Box δ, (∏ i, (r δ i (p i) : ℂ)⁻¹) * z ((C δ).indices p) := by
  simp only [tensorRows, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  symm
  refine Finset.sum_bij (fun p _ => (C δ).indices p) ?_ ?_ ?_ ?_
  · intro p _
    let _ : DecidableEq V := fun _ _ => Classical.propDecidable _
    exact Fintype.mem_piFinset.mpr fun i =>
      ((C δ).mem_support hV (r δ) i _).mpr ⟨p i,rfl⟩
  · intro a _ b _ he
    exact funext fun i => (C δ).injective hV i (congrFun he i)
  · intro q hq
    have hs : ∀ i, ∃ b, (C δ).index i b = q i := by
      let _ : DecidableEq V := fun _ _ => Classical.propDecidable _
      exact fun i => ((C δ).mem_support hV (r δ) i (q i)).mp (Fintype.mem_piFinset.mp hq i)
    choose p hp using hs
    exact ⟨p,Finset.mem_univ _,funext hp⟩
  intro p _
  exact congrArg (· * z ((C δ).indices p))
    (Finset.prod_congr rfl fun i _ => ((C δ).row_index hV (r δ) i (p i)).symm)

variable {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    (N : B.RegularNormalization) (frame : HaarFrame.{u})

/-- With a common scalar times local measure ratios, the tensor of the
constructed rows reads the normalized stable sum up to the common scalar. -/
theorem diagonal_regularRows (hd : ∀ p : Box δ, RegularOrbit.Admissible δ p) (a : ℂˣ)
    (hr : ∀ p : FactorChoice.Allowed δ, (C δ).ratio N p = a * ∏ i, r δ i (p.val i))
    (x : (D.fullTests frame).Q) :
    tensorRows (Y := fun _ => ζ.RegularStableClass V) (regularRows C r)
        (regularValues (D.fullTests frame) x) (fun _ => δ) =
      (a : ℂ) * (C δ).stableSum N frame (D.restrictClasses T.arch frame x) := by
  refine (tensor_regularRows T.arch C r δ (regularValues (D.fullTests frame) x)).trans ?_
  rw [FactorChoice.stableSum, LinearMap.sum_apply, Finset.mul_sum]
  let e : Box δ ≃ FactorChoice.Allowed δ := ⟨fun p => ⟨p,hd p⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro p
  rw [LinearMap.smul_apply, smul_eq_mul, D.restrictClasses_eval, hr, Units.val_mul,
    Units.coe_prod, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero a),
    one_mul, ← Finset.prod_inv_distrib]
  rfl

theorem regularRows_stableSum (hd : ∀ p : Box δ, RegularOrbit.Admissible δ p) (a : ℂˣ)
    (hr : ∀ p : FactorChoice.Allowed δ, (C δ).ratio N p = a * ∏ i, r δ i (p.val i))
    (f : D.fullSpace) (hf : D.restrictHeight f ∈ T.space) :
    tensorRows (Y := fun _ => ζ.RegularStableClass V) (regularRows C r)
        (regularValues (D.fullTests frame) ((D.fullTests frame).classOf f)) (fun _ => δ) =
      (a : ℂ) * B.regularStableSum δ ⟨_,hf⟩ := by
  rw [diagonal_regularRows C r δ N frame hd a hr]
  exact congrArg ((a : ℂ) * ·) ((C δ).stableSum_apply N frame (D.restrictHeight.rangeRestrict f) hf)

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
