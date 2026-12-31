import Langlands.Endoscopy.Real.ProductRealRotationTraceFrequencies
import Mathlib.Topology.Baire.Lemmas

/-! # Dense nonvanishing of twisted elliptic entries on simple coordinates -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology Filter
open EllipticDenominator (product product_ne_zero_iff)

variable {m : ℕ}

private theorem dense_ne_eval (i j : Fin m) (b : Bool) (h : i ≠ j ∨ b = true) :
    Dense {u : CompactElliptic m | u (some i) ≠ if b then (u (some j))⁻¹ else u (some j)} := by
  let e (i : Fin m) : CompactElliptic m →* Circle := Pi.evalMonoidHom _ (some i)
  let f : CompactElliptic m →* Circle := if b then (e j)⁻¹ else e j
  have hf (u) : f u = if b then (u (some j))⁻¹ else u (some j) := by
    cases b <;> rfl
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_contra hn
  have he : e i = f := by
    apply eq_characters_of_eventuallyEq (x := x)
    filter_upwards [ho.mem_nhds hx] with u hu
    rw [hf]
    exact Classical.byContradiction fun h' => hn ⟨u,hu,h'⟩
  let z : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have h1 := DFunLike.congr_fun he (Pi.mulSingle (some i) z)
  rw [hf] at h1
  change (Pi.mulSingle (some i) z : CompactElliptic m) (some i) = _ at h1
  rw [Pi.mulSingle_eq_same] at h1
  by_cases heq : j = i
  · subst j
    rw [ite_eq_left (h.resolve_left (not_not.mpr rfl)),Pi.mulSingle_eq_same] at h1
    have he' : Complex.I = Complex.I⁻¹ := congrArg (fun u : Circle => (u : ℂ)) h1
    rw [← mul_eq_one_iff_eq_inv₀ Complex.I_ne_zero,Complex.I_mul_I] at he'
    norm_num at he'
  · rw [Pi.mulSingle_eq_of_ne (mt Option.some.inj heq),inv_one,ite_self] at h1
    have he' := congrArg (fun u : Circle => (u : ℂ).im) h1
    norm_num [z] at he'

/-- Arbitrarily small perturbations of the ordinary circles yield simple spectrum. -/
theorem dense_simpleCoordinates (m : ℕ) : Dense (simpleCoordinates m) := by
  let P (i j : Fin m) := {u : CompactElliptic m | (i = j ∨ u (some i) ≠ u (some j)) ∧
    u (some i) ≠ (u (some j))⁻¹}
  have ho (i j : Fin m) : IsOpen (P i j) := by
    have h := isOpen_ne_fun (continuous_apply (A := fun _ : Option (Fin m) => Circle) (some i))
      (continuous_apply (some j)).inv
    by_cases hij : i = j
    · simpa [P,hij] using h
    · simpa [P,hij,Set.ofPred_and] using
        (isOpen_ne_fun (continuous_apply (some i)) (continuous_apply (some j))).inter h
  have hd (i j : Fin m) : Dense (P i j) := by
    have h := dense_ne_eval i j true (Or.inr rfl)
    by_cases hij : i = j
    · simpa [P,hij] using h
    · simpa [P,hij,Set.ofPred_and] using (dense_ne_eval i j false (Or.inl hij)).inter_of_isOpen_left h
        (isOpen_ne_fun (continuous_apply (some i)) (continuous_apply (some j)))
  have h : Dense (⋂ i, ⋂ j, P i j) := dense_iInter_of_isOpen (fun i => isOpen_iInter_of_finite (ho i))
    (fun i => dense_iInter_of_isOpen (ho i) (hd i))
  refine h.mono fun u hu => (product_ne_zero_iff _).mp ?_
  have hp (i j) := Set.mem_iInter.mp (Set.mem_iInter.mp hu i) j
  let a := includeCircle m u
  have hn (i j : Fin m) : a (some i) ≠ (a (some j))⁻¹ := by
    intro he
    exact (hp i j).2 (Circle.ext (congrArg Units.val he))
  unfold product
  apply mul_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr ?_
    rintro ⟨⟨i,j⟩,hij⟩ _
    apply mul_ne_zero
    · intro he
      have h' : a (some j) / a (some i) = 1 := Units.ext (sub_eq_zero.mp he).symm
      exact ((hp i j).1.resolve_left hij.ne) (Circle.ext (congrArg Units.val (div_eq_one.mp h').symm))
    · intro he
      have h' : (a (some i) * a (some j))⁻¹ = 1 := Units.ext (sub_eq_zero.mp he).symm
      exact hn i j (eq_inv_of_mul_eq_one_left (inv_eq_one.mp h'))
  · refine Finset.prod_ne_zero_iff.mpr fun i _ he => ?_
    have h' : (a (some i))⁻¹ * (a (some i))⁻¹ = 1 := Units.ext (by
      rw [Units.val_mul,← sq]; exact (sub_eq_zero.mp he).symm)
    exact hn i i (inv_eq_of_mul_eq_one_right h')

/-- Simple tuples with nonzero entry for one assignment of plane signs. -/
def nonzeroCoordinates (t : PairSigns m) (b : EvenOrthogonal.Half m → ℕ) (y : PairSigns m) :
    Set (CompactElliptic m) := {u | u ∈ simpleCoordinates m ∧ twistedEntry t b u y ≠ 0}

theorem isOpen_nonzeroCoordinates (t : PairSigns m) (b : EvenOrthogonal.Half m → ℕ)
    (y : PairSigns m) : IsOpen (nonzeroCoordinates t b y) := by
  have ho := (isOpen_simpleCoordinates m).isOpenMap_subtype_val _
    (isOpen_ne_fun (continuous_twistedEntry t b y) (continuous_const (y := (0 : ℂ))))
  convert ho using 1
  ext u
  exact ⟨fun h => ⟨⟨u,h.1⟩,h.2,rfl⟩,by rintro ⟨v,hv,rfl⟩; exact ⟨v.property,hv⟩⟩

theorem dense_nonzeroCoordinates_iff {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (t y : PairSigns m) :
    Dense (nonzeroCoordinates t (stableWeight k - torusRho m) y) ↔
      y none = t none ∧ positivePlanes y = positivePlanes t := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := h.nonempty
    rw [← (realEllipticWeylSum m t).1 y]
    by_contra! hn
    exact hu (by simp [twistedEntry,hn])
  · intro h
    have hd := (dense_twistedNumerator_ne_iff ha hp t y).mpr h
    refine ((dense_simpleCoordinates m).inter_of_isOpen_left hd (isOpen_simpleCoordinates m)).mono
      fun u hu => ⟨hu.1,fun he => ?_⟩
    have hz := twistedEntry_mul_twistedDenominator ha hp hu.1 t y
    rw [he,zero_mul] at hz
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hu.2) hz.symm

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
