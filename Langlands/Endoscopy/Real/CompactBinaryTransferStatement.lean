import Langlands.Endoscopy.Real.CompactBinaryFactorStatement
import Langlands.Endoscopy.Real.CompactBinaryOrbitalStatement
import Langlands.Representation.RealReductive.Bridge.BasicLineTrace

/-! # Compact binary transfer with arbitrary Haar measure on the point -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open EvenOrthogonal TraceFormula QuotientIntegration Weil.Archimedean RealWeil

namespace CompactBinary

/-- Use the whole point group for integration in the representation on the line. -/
abbrev PointDomain := (⊤ : Subgroup Unit)

def PointTrace (κ : Measure PointDomain) (F : Unit → ℂ) (z : ℂ) : Prop :=
  HasTraceOn (characterLine (1 : Unit →ₜ* ℂˣ)).action PointDomain κ F z

theorem pointTrace_iff (κ : Measure PointDomain) [IsHaarMeasure κ] (F : Unit → ℂ) (z : ℂ) :
    PointTrace κ F z ↔ z = (κ.real Set.univ : ℂ) * F () := by
  have h : PointTrace κ F ((κ.real Set.univ : ℂ) * F ()) := by
    have hi : Integrable (fun x : PointDomain => F x.val * ((1 : Unit →ₜ* ℂˣ) x.val : ℂ)) κ := by
      simp
    have ht := characterLine_trace (1 : Unit →ₜ* ℂˣ) PointDomain κ F hi
    have hF : (∫ h : PointDomain, F h.val ∂κ) = (κ.real Set.univ : ℂ) * F () := by
      change (∫ _ : PointDomain, F () ∂κ) = _
      rw [integral_const, Complex.real_smul]
    simpa [PointTrace, hF] using ht
  exact ⟨fun hz => HasTraceOn.unique hz h, fun hz => hz.symm ▸ h⟩

variable {d : ℝˣ} {r : ℝ} {e : Circle ≃ₜ* special 0 d}

section Mass

variable (t : special 0 d) [MeasurableSpace (stabilizer t)]

/-- At each point of the kernel of `1 - θ`, apply the absolute determinant of its
differential to compare the stabilizer density with the measure on the point. -/
def Synchronized (η : Measure (stabilizer t)) (κ : Measure PointDomain) : Prop :=
  ∀ x, η.real {x} * |deriv angleMap 0| = κ.real Set.univ

variable [BorelSpace (stabilizer t)]

theorem IsRotation.synchronized_iff (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (η : Measure (stabilizer t)) [η.IsHaarMeasure] (κ : Measure PointDomain) :
    Synchronized t η κ ↔ η.real Set.univ = κ.real Set.univ := by
  have : T2Space (special 0 d) := e.toHomeomorph.t2Space
  have : Finite (stabilizer t) := he.stabilizer_finite hr t
  let a : stabilizer t := ⟨e 1, (he.mem_stabilizer hr t 1).mpr (Or.inl rfl)⟩
  let b : stabilizer t := ⟨e (-1), (he.mem_stabilizer hr t (-1)).mpr (Or.inr rfl)⟩
  have hab : a ≠ b := by
    intro h
    have h' : (1 : Circle) = -1 := e.injective (congrArg Subtype.val h)
    have h'' := congrArg (fun y : Circle => (y : ℂ)) h'
    norm_num at h''
  have hu : Set.univ = ({a} : Set (stabilizer t)) ∪ {b} := by
    ext y
    have hy : y.val ∈ (stabilizer t : Set (special 0 d)) := y.property
    rw [he.stabilizer_eq hr] at hy
    exact iff_of_true (Set.mem_univ y) (hy.imp Subtype.ext Subtype.ext)
  have hs (x y : stabilizer t) : η.real {y} = η.real {x} := by
    have h : (fun h => (x * y⁻¹) * h) ⁻¹' ({x} : Set (stabilizer t)) = {y} := by
      ext k
      simp [mul_assoc, inv_mul_eq_one, eq_comm]
    rw [measureReal_def, measureReal_def, ← h, measure_preimage_mul]
  have hm (x : stabilizer t) : η.real {x} * |deriv angleMap 0| = η.real Set.univ := by
    rw [angle_deriv, abs_of_pos zero_lt_two, mul_two, hu,
      measureReal_union (Set.disjoint_singleton.mpr hab) isClosed_singleton.measurableSet,
      hs x a, hs x b]
  exact ⟨fun h => (hm a).symm.trans (h a), fun h x => (hm x).trans h⟩

end Mass

variable {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (u : ℂˣ ≃* dual 0)
    (φ : OrthogonalSection 0 χ) (s : fullParameterCentralizer φ.toFull)
    (hs : parameterComponent φ.toFull s = -1) (P : Pairing)

/-- Transfer on the outer coset for the trivial pure twist. -/
def MatchesPoint (hj : χ j = -1) (u : ℂˣ ≃* dual 0) (φ : OrthogonalSection 0 χ)
    (s : fullParameterCentralizer φ.toFull) (hs : parameterComponent φ.toFull s = -1)
    (P : Pairing) (e : Circle ≃ₜ* special 0 d) (t : special 0 d)
    [MeasurableSpace (LeftQuotient (stabilizer t))] (ν : Measure (LeftQuotient (stabilizer t)))
    (f : special 0 d → ℂ) (F : Unit → ℂ) : Prop :=
  PointTransfer t ν (absolute P 1 (e.symm t) (fullClass hj u φ s hs)).val f F

theorem matchesPoint_iff (e : Circle ≃ₜ* special 0 d) (t : special 0 d)
    [MeasurableSpace (LeftQuotient (stabilizer t))] (ν : Measure (LeftQuotient (stabilizer t)))
    (f : special 0 d → ℂ) (F : Unit → ℂ) :
    MatchesPoint hj u φ s hs P e t ν f F ↔
      F () = twistedOrbitalIntegral (action 0 d (-1)) t ν f := by
  rw [MatchesPoint, absolute_trivial, PointTransfer, Units.val_one, one_mul]

theorem existsUnique_matchesPoint (e : Circle ≃ₜ* special 0 d) (t : special 0 d)
    [MeasurableSpace (LeftQuotient (stabilizer t))] (ν : Measure (LeftQuotient (stabilizer t)))
    (f : special 0 d → ℂ) : ∃! F, MatchesPoint hj u φ s hs P e t ν f F := by
  simp_rw [matchesPoint_iff]
  exact ⟨fun _ => _, rfl, fun F h => funext fun _ => h⟩

section Identity

variable [MeasurableSpace (domain d)] [BorelSpace (domain d)]

/-- The trace on the point equals both weighted sums on the outer coset. -/
def TransferIdentity (hj : χ j = -1) (u : ℂˣ ≃* dual 0) (φ : OrthogonalSection 0 χ)
    (s : fullParameterCentralizer φ.toFull) (hs : parameterComponent φ.toFull s = -1)
    (P : Pairing) (e : Circle ≃ₜ* special 0 d) (μ : Measure Circle) (t : special 0 d)
    [MeasurableSpace (LeftQuotient (stabilizer t))] (ν : Measure (LeftQuotient (stabilizer t)))
    (κ : Measure PointDomain) : Prop :=
  let p := projection φ
  ∀ (f : special 0 d → ℂ), Continuous f → ∀ F, MatchesPoint hj u φ s hs P e t ν f F →
    ∃ z, PointTrace κ F z ∧
      HasRefinedCosetSum family even p correction (packet d) (fun _ => fibre d p)
        (domain d) (μ.map (liftChart e)) f s z ∧
      HasEvenExtensionSum family even p correction (packet d) (fun _ => fibre d p)
        (domain d) (μ.map (liftChart e)) f s z

/-- Moving the point volume from the operator trace into the transferred value
identifies the normalized identity with the scalar comparison. -/
theorem transferIdentity_iff (e : Circle ≃ₜ* special 0 d) (μ : Measure Circle) (t : special 0 d)
    [MeasurableSpace (LeftQuotient (stabilizer t))] (ν : Measure (LeftQuotient (stabilizer t)))
    (κ : Measure PointDomain) [κ.IsHaarMeasure] :
    TransferIdentity hj u φ s hs P e μ t ν κ ↔
      PointIdentity φ s e μ t ν (κ.real Set.univ : ℂ) := by
  constructor
  · intro h f hf F hF
    let G : Unit → ℂ := fun _ => twistedOrbitalIntegral (action 0 d (-1)) t ν f
    have hm : MatchesPoint hj u φ s hs P e t ν f G :=
      (matchesPoint_iff hj u φ s hs P e t ν f G).mpr rfl
    obtain ⟨z, hz, hsum⟩ := h f hf G hm
    have heq : z = F () := ((pointTrace_iff κ G z).mp hz).trans hF.symm
    exact heq ▸ hsum
  · intro h f hf F hF
    let G : Unit → ℂ := fun _ => (κ.real Set.univ : ℂ) * F ()
    have hm : PointTransfer t ν (κ.real Set.univ : ℂ) f G :=
      congrArg ((κ.real Set.univ : ℂ) * ·) ((matchesPoint_iff hj u φ s hs P e t ν f F).mp hF)
    exact ⟨G (), (pointTrace_iff κ F _).mpr rfl, h f hf G hm⟩

end Identity

end CompactBinary

open CompactBinary

/-- Normalized endoscopic transfer to a point for every stable compact binary section.
The trace identity holds for all matching tests precisely with synchronized measures. -/
def CompactBinaryTransferStatement : Prop :=
  (∃! P : Pairing, Perfect P) ∧
  ∀ (d : ℝˣ) (hd : d.val < 0) (a : ℂ) (ha : a ^ 2 = algebraMap ℝ ℂ d.val),
    ∃ e : Circle ≃ₜ* special 0 d, IsRotation (Real.sqrt (-d.val)) e ∧
    ∀ φ : OrthogonalSection 0 (realDiscriminant d a ha), φ.Stable →
      (∃ s : fullParameterCentralizer φ.toFull, parameterComponent φ.toFull s = -1) ∧
      ∀ [MeasurableSpace (special 0 d)] [BorelSpace (special 0 d)]
        [MeasurableSpace (domain d)] [BorelSpace (domain d)]
        (t : special 0 d) [MeasurableSpace (stabilizer t)] [BorelSpace (stabilizer t)]
        [MeasurableSpace (LeftQuotient (stabilizer t))] [BorelSpace (LeftQuotient (stabilizer t))]
        (μ : Measure Circle) [μ.IsHaarMeasure] (κ : Measure PointDomain) [κ.IsHaarMeasure],
        (∃ (η : Measure (stabilizer t)) (_ : η.IsHaarMeasure) (_ : IsMulRightInvariant η),
          Synchronized t η κ ∧ CompatibleMeasureExists (stabilizer t) (μ.map e) η) ∧
        ∀ (η : Measure (stabilizer t)) [η.IsHaarMeasure] [IsMulRightInvariant η]
          (ν : Measure (LeftQuotient (stabilizer t))), IsCompatible (stabilizer t) (μ.map e) η ν →
          ∀ (s : fullParameterCentralizer φ.toFull) (hs : parameterComponent φ.toFull s = -1)
            (u : ℂˣ ≃* dual 0) (P : Pairing), Perfect P →
            (∀ f : special 0 d → ℂ, Continuous f →
              Integrable (twistedOrbitFunction (action 0 d (-1)) t f) ν ∧
              ∃! F, MatchesPoint (nonsplit_sign hd a ha) u φ s hs P e t ν f F) ∧
            (TransferIdentity (nonsplit_sign hd a ha) u φ s hs P e μ t ν κ ↔ Synchronized t η κ)

end Langlands.Endoscopy.Real
