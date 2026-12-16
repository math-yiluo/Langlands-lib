import Langlands.Endoscopy.Real.CompactBinaryChartStatement
import Langlands.Endoscopy.Real.WhittakerSignStatement
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The compact binary packet and the twisted orbital integral -/

noncomputable section

open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil Packet Multiplicative

universe u

local notation "Δ" => Multiplicative (ZMod 2)

namespace CompactBinary

variable {d : ℝˣ} {r : ℝ} {e : Circle ≃ₜ* special 0 d}

/-- The permutation sign on the empty set of positive noncompact roots. -/
def correction := whittakerSign (evenRootAction 1)

theorem correction_eq_one : correction = 1 := by
  have h : evenRootAction 1 = 1 := by
    apply MonoidHom.ext
    intro a
    apply Equiv.ext
    intro x
    exact False.elim ((lt_irrefl _) ((Subsingleton.elim x.1.val.2 x.1.val.1) ▸ x.1.property.1))
  rw [correction, h]
  ext a
  simp [whittakerSign]

/-- Twisted conjugation of `t` by the rotation `e z`. -/
def twistedOrbit (e : Circle ≃ₜ* special 0 d) (t : special 0 d) (z : Circle) :=
  e z * t * (action 0 d (-1) (e z))⁻¹

theorem IsRotation.orbit (he : IsRotation r e) (hr : r ^ 2 = -d.val) (t z : Circle) :
    twistedOrbit e (e t) z = e (t * z ^ 2) := by
  rw [twistedOrbit, he.inversion hr, map_inv, inv_inv, ← map_mul, ← map_mul,
    mul_comm z t, mul_assoc, sq]

theorem circle_square_surjective : Function.Surjective (powMonoidHom 2 : Circle →* Circle) := by
  intro z
  refine ⟨Circle.exp (Complex.arg z / 2), ?_⟩
  change Circle.exp (Complex.arg z / 2) ^ 2 = z
  rw [← Circle.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Circle.ext
  simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-- Every point lies in the twisted conjugacy class of every other point. -/
theorem IsRotation.transitive (he : IsRotation r e) (hr : r ^ 2 = -d.val) (t : special 0 d) :
    Function.Surjective (twistedOrbit e t) := by
  obtain ⟨a, rfl⟩ := e.surjective t
  intro g
  obtain ⟨b, rfl⟩ := e.surjective g
  obtain ⟨z, hz⟩ := circle_square_surjective (a⁻¹ * b)
  change z ^ 2 = a⁻¹ * b at hz
  exact ⟨z, by rw [he.orbit hr, hz, mul_inv_cancel_left]⟩

variable (μ : Measure Circle) [μ.IsHaarMeasure]

/-- No factor of two occurs for the pushforward of Haar measure by squaring. -/
theorem IsRotation.orbital_integral (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (t : special 0 d) (f : special 0 d → ℂ) (hf : Continuous f) :
    (∫ z, f (twistedOrbit e t z) ∂μ) = ∫ z, f (e z) ∂μ := by
  obtain ⟨a, rfl⟩ := e.surjective t
  have hs : MeasurePreserving (powMonoidHom 2 : Circle →* Circle) μ μ :=
    MonoidHom.measurePreserving (continuous_id.pow 2) circle_square_surjective rfl
  have hp : MeasurePreserving (fun z : Circle => a * z ^ 2) μ μ :=
    (measurePreserving_mul_left μ a).comp hs
  simp_rw [he.orbit hr]
  have h := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => f (e z)) (μ.map (fun z => a * z ^ 2)) from
      (hf.comp e.continuous).aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.symm

/-- Integration over the whole connected group via the subgroup convention. -/
abbrev domain (d : ℝˣ) := (⊤ : Subgroup (special 0 d))

def liftChart (e : Circle ≃ₜ* special 0 d) (z : Circle) : domain d := ⟨e z, trivial⟩

theorem liftChart_continuous (e : Circle ≃ₜ* special 0 d) : Continuous (liftChart e) :=
  e.continuous.subtype_mk _

variable [MeasurableSpace (domain d)] [BorelSpace (domain d)]

theorem IsRotation.trace_integral (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (t : special 0 d) (f : special 0 d → ℂ) (hf : Continuous f) :
    Integrable (fun g : domain d => f g) (μ.map (liftChart e)) ∧
    (∫ g : domain d, f g ∂μ.map (liftChart e)) = ∫ z, f (twistedOrbit e t z) ∂μ := by
  have hm := (liftChart_continuous e).measurable.aemeasurable (μ := μ)
  have h : Continuous (fun g : domain d => f g) := hf.comp continuous_subtype_val
  constructor
  · rw [integrable_map_measure h.aestronglyMeasurable hm]
    exact (h.comp (liftChart_continuous e)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rw [integral_map hm h.aestronglyMeasurable, he.orbital_integral μ hr t f hf]
    rfl

/-- The stable compact binary packet has one occurrence and trivial pairing. -/
def packet (d : ℝˣ) :
    PairedPacket.{_,0,0} (HilbertRepresentation.{0,0} (special 0 d)) (family.SOEven even) where
  Occ := Unit
  label _ := characterLine 1
  pairing _ := 1

/-- Extensions of the trivial character matched by their component values. -/
def fibre (d : ℝˣ) {D : Type u} [Group D] (p : D →* Multiplicative (family.OEven even)) :=
  lineFibre (realOuterAction 0 d binarySigns) 1 (fun _ _ => rfl) determinant p

/-- Both sums are tested against the same function, with Haar measure
transported along the circle chart. -/
def HasComparison (e : Circle ≃ₜ* special 0 d) {D : Type u} [Group D]
    (p : D →* Multiplicative (family.OEven even)) : Prop :=
  (fibre d p).IsCorrespondence p (evenProjection family even) 1 (characterLine 1) ∧
  ∀ [MeasurableSpace (domain d)] [BorelSpace (domain d)] (μ : Measure Circle) [μ.IsHaarMeasure]
    (f : special 0 d → ℂ), Continuous f → ∀ s : D, determinant (p s) = ofAdd 1 →
    ∀ (t : special 0 d) (z : ℂ),
      let val := ∫ x, f (twistedOrbit e t x) ∂μ
      (HasRefinedCosetSum family even p correction (packet d) (fun _ => fibre d p)
        (domain d) (μ.map (liftChart e)) f s z ↔ z = val) ∧
      (HasEvenExtensionSum family even p correction (packet d) (fun _ => fibre d p)
        (domain d) (μ.map (liftChart e)) f s z ↔ z = val)

/-- Evaluation of the sums on an actual element of the outer centralizer coset. -/
theorem HasComparison.evaluate {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection 0 χ}
    (hc : HasComparison e (projection φ))
    (f : special 0 d → ℂ) (hf : Continuous f)
    (s : fullParameterCentralizer φ.toFull) (hs : parameterComponent φ.toFull s = -1)
    (t : special 0 d) :
    let p := projection φ
    let val := ∫ x, f (twistedOrbit e t x) ∂μ
    HasRefinedCosetSum family even p correction (packet d) (fun _ => fibre d p)
      (domain d) (μ.map (liftChart e)) f s val ∧
    HasEvenExtensionSum family even p correction (packet d) (fun _ => fibre d p)
      (domain d) (μ.map (liftChart e)) f s val := by
  have h : determinant (projection φ s) = ofAdd 1 := by
    apply binarySigns.injective
    rw [projection_det, hs]
    rfl
  have ht := hc.2 μ f hf s h t (∫ x, f (twistedOrbit e t x) ∂μ)
  exact ⟨ht.1.mpr rfl, ht.2.mpr rfl⟩

omit [MeasurableSpace (domain d)] [BorelSpace (domain d)] in
theorem nonsplit_sign (hd : d.val < 0) (a : ℂ) (ha : a ^ 2 = algebraMap ℝ ℂ d.val) :
    realDiscriminant d a ha j = -1 := by
  rw [realDiscriminant_j, ite_eq_right (not_lt.mpr hd.le)]

theorem parameter_finite (hc : CompactBinaryCentralizerStatement)
    {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (φ : OrthogonalSection 0 χ) (hs : φ.Stable) :
    Finite (fullParameterCentralizer φ.toFull) := by
  obtain ⟨h, hh⟩ := normalize φ hj hs
  obtain ⟨E, _⟩ := hc hj φ h hh
  exact Finite.of_equiv _ E.toEquiv

end CompactBinary

open CompactBinary

/-- For the negative real discriminant the singleton packet gives the
twisted orbit integral at the full centralizer and every finite refinement. -/
def CompactBinaryPacketStatement : Prop :=
  ∀ (d : ℝˣ), d.val < 0 → ∀ (a : ℂ) (ha : a ^ 2 = algebraMap ℝ ℂ d.val),
    ∃ e : Circle ≃ₜ* special 0 d, IsRotation (Real.sqrt (-d.val)) e ∧
      (∀ φ : OrthogonalSection 0 (realDiscriminant d a ha), φ.Stable →
        (∀ u : ℂˣ ≃* dual 0, ∀ ξ : special 0 d →ₜ* ℂˣ, Matches e u φ ξ ↔ ξ = 1) ∧
        Function.Surjective (projection φ) ∧ HasComparison e (projection φ)) ∧
      ∀ {D : Type u} [Group D] [Finite D] (p : D →* Multiplicative (family.OEven even)),
        Function.Surjective p → HasComparison e p

end Langlands.Endoscopy.Real
