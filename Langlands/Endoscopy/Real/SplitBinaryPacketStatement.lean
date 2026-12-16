import Langlands.Endoscopy.Real.RankOneFibreStatement
import Langlands.Endoscopy.Real.RealOuterPacketStatement
import Langlands.Endoscopy.Real.SplitBinaryCentralizerStatement
import Langlands.Weil.RealAbelianizationStatement

/-! # The outer packet sum on the split real binary group -/

noncomputable section

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean Packet Multiplicative

universe d

local notation "Δ" => Multiplicative (ZMod 2)

/-- The component identification on the repeated pair of lines. -/
def binaryComponent : Multiplicative (binaryFamily.OEven binary_even) ≃* Δ :=
  MulEquiv.ofBijective _ binary_bijective

variable {d₀ : ℝˣ} {r : ℝ}

/-- Split torus coordinates compatible with the distinguished reflection. -/
structure BinaryChart (d₀ : ℝˣ) (r : ℝ) where
  e : ℝˣ ≃* special 0 d₀
  diag : ∀ t, sourceMatrix r (e t).val = binaryDiagonal t
  inversion : ∀ t, action 0 d₀ (-1) (e t) = e t⁻¹

theorem binaryChart_exists (hr : r ^ 2 = d₀.val) : Nonempty (BinaryChart d₀ r) := by
  obtain ⟨e, he⟩ := binary ℝ d₀ r hr
  exact ⟨e, fun t => (he t).1, fun t => (he t).2⟩

/-- The split matrix entries are continuous in the real matrix topology. -/
theorem continuous_sourceMatrix (m : ℕ) (d₀ : ℝˣ) (r : ℝ) :
    Continuous (sourceMatrix (m := m) (d := d₀) r) := by
  have h : Continuous (matrix (m := m) (d := d₀)) := by
    have hc : Continuous (realFullGL m d₀) := continuous_induced_dom
    exact Units.continuous_val.comp hc
  exact ((continuous_const (y := changeBasis m r)).mul h).mul
    (continuous_const (y := (changeBasis m r)⁻¹))

namespace BinaryChart

variable (E : BinaryChart d₀ r)

/-- Reading the first split diagonal entry is continuous. -/
theorem continuous_coordinate : Continuous E.e.symm := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  refine (((continuous_sourceMatrix 0 d₀ r).comp continuous_subtype_val).matrix_elem
    (.inl none) (.inl none)).congr ?_
  intro g
  obtain ⟨t, rfl⟩ := E.e.surjective g
  change sourceMatrix r (E.e t).val (.inl none) (.inl none) = (E.e.symm (E.e t) : ℝ)
  rw [E.diag, E.e.symm_apply_apply]
  simp [binaryDiagonal]

/-- Match the Weil character on both lines, using the given torus coordinate. -/
def Matches (φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ))
    (ξ : special 0 d₀ →ₜ* ℂˣ) : Prop :=
  ∀ w, sourceMatrix (1 : ℂ) (φ.toFull w) =
    binaryDiagonal (ξ (E.e (RealWeil.abelianCoordinate w)))

theorem matches_unique {φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ)}
    {ξ ξ' : special 0 d₀ →ₜ* ℂˣ} (h : E.Matches φ ξ) (h' : E.Matches φ ξ') : ξ = ξ' := by
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨t, rfl⟩ := E.e.surjective g
  obtain ⟨w, rfl⟩ := RealWeil.abelianCoordinate_surjective t
  apply Units.ext
  simpa [binaryDiagonal] using congrArg (fun M => M (.inl none) (.inl none)) ((h w).symm.trans (h' w))

include E in
/-- Inversion leaves every character of exponent dividing two invariant. -/
theorem invariant (ξ : special 0 d₀ →ₜ* ℂˣ) (hξ : ∀ g, ξ g ^ 2 = 1) :
    ∀ a g, ξ (realOuterAction 0 d₀ binarySigns a g) = ξ g := by
  intro a g
  change ξ (action 0 d₀ (binarySigns a) g) = _
  rcases Int.units_eq_one_or (binarySigns a) with h | h
  · rw [h, map_one]; rfl
  obtain ⟨t, rfl⟩ := E.e.surjective g
  rw [h, E.inversion, map_inv, map_inv]
  exact inv_eq_of_mul_eq_one_right (by rw [← sq, hξ])

/-- Descend the repeated Weil character and transport it to the real group. -/
theorem exists_character (hb : SplitBinaryCentralizerStatement.{0})
    (ha : RealWeil.AbelianizationStatement.{0})
    (φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ)) (hs : φ.Stable) :
    ∃! ξ : special 0 d₀ →ₜ* ℂˣ, E.Matches φ ξ ∧ ∀ g, ξ g ^ 2 = 1 := by
  obtain ⟨χ, hχ⟩ := (hb φ hs).1
  obtain ⟨ν, ⟨hv, hq, _⟩, _⟩ := (ha.quadratic χ (fun w => (hχ w).1)).2
  let ξ : special 0 d₀ →ₜ* ℂˣ := ν.comp ⟨E.e.symm.toMonoidHom, E.continuous_coordinate⟩
  have hm : E.Matches φ ξ := by
    intro w
    change _ = binaryDiagonal (ν (E.e.symm (E.e (RealWeil.abelianCoordinate w))))
    rw [E.e.symm_apply_apply, ← hv, (hχ w).2]
  exact ⟨ξ, ⟨hm, fun g => hq (E.e.symm g)⟩, fun _ h => E.matches_unique h.1 hm⟩

end BinaryChart

/-- The singleton split torus packet with trivial connected pairing. -/
def binaryPacket (ξ : special 0 d₀ →ₜ* ℂˣ) :
    PairedPacket.{_,0,0} (HilbertRepresentation.{0,0} (special 0 d₀))
      (binaryFamily.SOEven binary_even) where
  Occ := Unit
  label _ := characterLine ξ
  pairing _ := 1

/-- Evaluate both sums for arbitrary finite refinements of the actual full
component group. The correction is evaluated at the outer component. -/
def HasBinaryComparison (ξ : special 0 d₀ →ₜ* ℂˣ)
    (hi : ∀ a g, ξ (realOuterAction 0 d₀ binarySigns a g) = ξ g) : Prop :=
  ∀ {D : Type d} [Group D] [Finite D] (p : D →* Multiplicative (binaryFamily.OEven binary_even)),
    Function.Surjective p →
    let B := lineFibre (realOuterAction 0 d₀ binarySigns) ξ hi binaryComponent p
    B.IsCorrespondence p (evenProjection binaryFamily binary_even) 1 (characterLine ξ) ∧
    ∀ (ε : Δ →* ℂˣ) (H : Subgroup (special 0 d₀)) [MeasurableSpace H] [BorelSpace H]
      (μ : Measure H) (f : special 0 d₀ → ℂ), Integrable (fun h : H => f h * (ξ h : ℂ)) μ →
      ∀ s : D, binaryComponent (p s) = ofAdd 1 → ∀ z : ℂ,
        let val := (ε (ofAdd 1) : ℂ) * ∫ h : H, f h * (ξ h : ℂ) ∂μ
        (HasRefinedCosetSum binaryFamily binary_even p ε (binaryPacket ξ) (fun _ => B) H μ f s z ↔
          z = val) ∧
        (HasEvenExtensionSum binaryFamily binary_even p ε (binaryPacket ξ) (fun _ => B) H μ f s z ↔
          z = val)

/-- Every stable split binary Weil section determines a unique quadratic or
trivial torus character. The associated explicit packet realizes the corrected
outer sum, including its expression using arbitrary extensions. -/
def SplitBinaryPacketStatement : Prop :=
  ∀ (d₀ : ℝˣ) (r : ℝ), r ^ 2 = d₀.val → Nonempty (BinaryChart d₀ r) ∧
    ∀ (E : BinaryChart d₀ r) (φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ)), φ.Stable →
      ∃! ξ : special 0 d₀ →ₜ* ℂˣ, E.Matches φ ξ ∧
        ∃ hξ : ∀ g, ξ g ^ 2 = 1, HasBinaryComparison.{d} ξ (E.invariant ξ hξ)

/-- The determinant sign of a centralizer element specifies the same component
as the quotient of the two repeated lines. -/
theorem binaryComponent_projection {Γ : Type*} [Group Γ] (ρ : Γ →* full 0 (1 : ℂˣ))
    (g : fullParameterCentralizer ρ) :
    binarySigns (binaryComponent (binaryProjection ρ g)) = parameterComponent ρ g := by
  change binarySigns (binaryComponent (binaryComponent.symm (binarySigns.symm
    (parameterComponent ρ g)))) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

set_option maxHeartbeats 600000 in
/-- Assemble the singleton calculation from the refined line and the general
comparison theorem. -/
theorem binaryComparison_of_line
    (hl : RankOneFibreStatement.{0,0,0,d}) (he : EvenOuterPacketStatement.{0,0,0,0,d,0,0})
    (ξ : special 0 d₀ →ₜ* ℂˣ) (hq : ∀ g, ξ g ^ 2 = 1)
    (hi : ∀ a g, ξ (realOuterAction 0 d₀ binarySigns a g) = ξ g) :
    HasBinaryComparison.{d} ξ hi := by
  classical
  intro D _ _ p hp
  let α := realOuterAction 0 d₀ binarySigns
  let B := lineFibre α ξ hi binaryComponent p
  obtain ⟨hc, ht⟩ := hl (A := Δ) (by decide) α ξ hq hi binaryComponent p hp
  refine ⟨hc, ?_⟩
  intro ε H _ _ μ f hf s hs z
  let val := (ε (ofAdd 1) : ℂ) * ∫ h : H, f h * (ξ h : ℂ) ∂μ
  have ha : (evenProjection binaryFamily binary_even (p s))⁻¹ = ofAdd 1 := by
    change (binaryComponent (p s))⁻¹ = _
    rw [hs]
    decide
  obtain ⟨κ, _, hk⟩ := he binaryFamily binary_even ⟨true, odd_one⟩
  have hη (k : (binaryPacket ξ).Occ) :
      ((binaryPacket ξ).pairing k).toMonoidHom.toHomUnits.comp κ.symm.toMonoidHom = 1 := by
    ext x
    change ((1 : AddChar (binaryFamily.SOEven binary_even) ℂ) (κ.symm x).toAdd) = 1
    simp
  obtain ⟨hu, heq⟩ := hk α (continuous_realOuterAction 0 d₀ binarySigns _) p hp ε
    (binaryPacket ξ) (fun _ => B)
    (fun k => ⟨characterLine_irreducible ξ, characterLine_unitary ξ hq, by rw [hη]; exact hc⟩)
    H μ f s ha (fun _ => ⟨_, characterLine_trace ξ H μ f hf⟩)
  have hv : HasRefinedCosetSum binaryFamily binary_even p ε (binaryPacket ξ) (fun _ => B)
      H μ f s val := by
    refine ⟨Finset.univ, fun _ => val, ?_, ?_, ?_⟩
    · intro k
      refine ⟨fun _ => ⟨LinearIsometryEquiv.refl ℂ ℂ, ?_⟩, fun _ => Finset.mem_univ _⟩
      intro g x
      change (ξ g : ℂ) • x = (ξ (α _ g) : ℂ) • x
      unfold α
      rw [hi]
    · intro k _
      let l : ComponentExtension binaryComponent.toMonoidHom 1 := ⟨1, rfl⟩
      refine ⟨l, ?_⟩
      have hv' : val = (ε (binaryComponent (p s))⁻¹ : ℂ) * ∫ h : H, f h * (ξ h : ℂ) ∂μ := by
        rw [show (binaryComponent (p s))⁻¹ = ofAdd 1 from ha]
      rw [hv']
      exact ht H μ f hf s ε l
    · change val = ∑ _ : Unit, val
      simp
  have hz : HasRefinedCosetSum binaryFamily binary_even p ε (binaryPacket ξ) (fun _ => B)
      H μ f s z ↔ z = val := ⟨fun h => hu.unique h hv, fun h => h.symm ▸ hv⟩
  exact ⟨hz, (heq z).symm.trans hz⟩

/-- The four structural inputs suffice for the split real packet. -/
theorem SplitBinaryPacketStatement.of_line (hb : SplitBinaryCentralizerStatement.{0})
    (ha : RealWeil.AbelianizationStatement.{0}) (hl : RankOneFibreStatement.{0,0,0,d})
    (he : EvenOuterPacketStatement.{0,0,0,0,d,0,0}) : SplitBinaryPacketStatement.{d} := by
  intro d₀ r hr
  refine ⟨binaryChart_exists hr, ?_⟩
  intro E φ hs
  obtain ⟨ξ, ⟨hm, hξ⟩, _⟩ := E.exists_character hb ha φ hs
  exact ⟨ξ, ⟨hm, hξ, binaryComparison_of_line hl he ξ hξ _⟩,
    fun _ h => E.matches_unique h.1 hm⟩

/-- At an actual outer centralizer element, use the full component quotient
itself for the labels. A compactly supported continuous test on the integration
subgroup suffices when the measure is finite on compact sets. -/
theorem HasBinaryComparison.compact {ξ : special 0 d₀ →ₜ* ℂˣ}
    {hi : ∀ a g, ξ (realOuterAction 0 d₀ binarySigns a g) = ξ g}
    (hc : HasBinaryComparison.{0} ξ hi)
    {φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ)}
    (g : fullParameterCentralizer φ.toFull)
    (hg : parameterComponent φ.toFull g = -1) (ε : Δ →* ℂˣ)
    (H : Subgroup (special 0 d₀)) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : special 0 d₀ → ℂ)
    (hf : Continuous (fun h : H => f h)) (hs : HasCompactSupport (fun h : H => f h)) :
    let p := MonoidHom.id (Multiplicative (binaryFamily.OEven binary_even))
    let B := lineFibre (realOuterAction 0 d₀ binarySigns) ξ hi binaryComponent p
    let s := binaryProjection φ.toFull g
    let val := (ε (ofAdd 1) : ℂ) * ∫ h : H, f h * (ξ h : ℂ) ∂μ
    HasRefinedCosetSum binaryFamily binary_even p ε (binaryPacket ξ) (fun _ => B) H μ f s val ∧
    HasEvenExtensionSum binaryFamily binary_even p ε (binaryPacket ξ) (fun _ => B) H μ f s val := by
  have h : binaryComponent (binaryProjection φ.toFull g) = ofAdd 1 := by
    apply binarySigns.injective
    rw [binaryComponent_projection, hg]
    rfl
  have hint : Integrable (fun h : H => f h * (ξ h : ℂ)) μ := by
    have ht := (Units.continuous_val.comp ξ.continuous).comp (continuous_subtype_val (p := fun x => x ∈ H))
    exact (hf.mul ht).integrable_of_hasCompactSupport hs.mul_right
  let _ : Finite (Multiplicative (binaryFamily.OEven binary_even)) :=
    Finite.of_injective _ binaryComponent.injective
  have hh := (hc (MonoidHom.id _) Function.surjective_id).2 ε H μ f hint
    (binaryProjection φ.toFull g) h ((ε (ofAdd 1) : ℂ) * ∫ h : H, f h * (ξ h : ℂ) ∂μ)
  exact ⟨hh.1.mpr rfl, hh.2.mpr rfl⟩

/-- The trivial discriminant action used above is the action from the real
quadratic space with the given real square root. -/
theorem split_realDiscriminant (hr : r ^ 2 = d₀.val) :
    realDiscriminant d₀ (algebraMap ℝ ℂ r) (by rw [← map_pow, hr]) = 1 := by
  apply MonoidHom.ext
  intro w
  simp [realDiscriminant, discrSign]
  exact (RealWeil.toGalois w).commutes r

/-- In the reverse direction every quadratic or trivial torus character occurs
from a stable section. -/
theorem BinaryChart.exists_section (E : BinaryChart d₀ r) (ξ : special 0 d₀ →ₜ* ℂˣ)
    (hq : ∀ g, ξ g ^ 2 = 1) :
    ∃ φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ), φ.Stable ∧ E.Matches φ ξ := by
  obtain ⟨e, he⟩ := binary ℂ 1 1 (by simp)
  let χ := ξ.toMonoidHom.comp (E.e.toMonoidHom.comp RealWeil.abelianCoordinate.toMonoidHom)
  let ψ := e.toMonoidHom.comp χ
  let φ : OrthogonalSection 0 (1 : RealWeil →* ℤˣ) :=
    ⟨{ toFun := fun w => ⟨ψ w, w⟩
       map_one' := by simp only [map_one]; rfl
       map_mul' := by
        intro w v
        change (⟨ψ (w * v), w * v⟩ : dual 0 ⋊[EvenOrthogonal.twist 0 (1 : RealWeil →* ℤˣ)]
          RealWeil) = ⟨ψ w * dualAction 0 1 (ψ v), w * v⟩
        rw [map_mul, map_one]
        rfl }, by apply MonoidHom.ext; intro w; rfl⟩
  refine ⟨φ, (split_binary_stable φ).mpr ?_, ?_⟩
  · intro w
    change e (ξ (E.e (RealWeil.abelianCoordinate w))) ^ 2 = 1
    rw [← map_pow, hq, map_one]
  · intro w
    change sourceMatrix (1 : ℂ) ((e (χ w)).val * component 0 (1 : ℂˣ) 1) = binaryDiagonal (χ w)
    rw [map_one, mul_one]
    exact (he (χ w)).1

end Langlands.Endoscopy.Real
