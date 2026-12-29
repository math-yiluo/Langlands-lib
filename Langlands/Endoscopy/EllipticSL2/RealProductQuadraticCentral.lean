import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticOrbital

/-! # Rational central targets in simultaneous orbital interpolation -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K}

/-- The same central sign at every selected real place. -/
def DiagonalCentral {e : I → ℝ} (v : Points e) : Prop :=
  v = 1 ∨ v = fun i => torusMinusOne (e i)

theorem atReal_minusOne (d : K) :
    atReal r (torusMinusOne d) = fun i => torusMinusOne (radicands r d i) := by
  funext i
  apply Subtype.ext
  apply Units.ext
  change mapExtension (embedding r i) d (-1) = -1
  rw [map_neg, map_one]

theorem diagonalCentral_atReal {v : Torus d} (i : I)
    (hi : (atReal r v i).val.val.im = 0) : DiagonalCentral (atReal r v) := by
  have hv : v.val.val.im = 0 :=
    (embedding r i).injective (hi.trans (map_zero _).symm)
  have hsq : v.val.val.re ^ 2 = 1 := by
    have hn := norm_one v
    rw [QuadraticAlgebra.norm_def, hv] at hn
    linear_combination hn
  rcases sq_eq_one_iff.mp hsq with h | h
  · have he : v = 1 := Subtype.ext (Units.ext (QuadraticAlgebra.ext h hv))
    left
    rw [he]
    exact funext fun j => map_one (mapTorus (embedding r j) d)
  · have he : v = torusMinusOne d := by
      apply Subtype.ext
      apply Units.ext
      change v.val.val = -1
      ext <;> simp [h, hv]
    right
    rw [he, atReal_minusOne]

variable [Fact (¬ IsSquare d)]

theorem centralLift_iff {v : Points (radicands r d)} (hv : ∀ i, (v i).val.val.im = 0) :
    (∃ x : (Extension d)ˣ, atReal r (hilbertMap d x) = v) ↔ DiagonalCentral v := by
  constructor
  · rintro ⟨x, rfl⟩
    cases isEmpty_or_nonempty I with
    | inl h => exact Or.inl (funext fun i => isEmptyElim i)
    | inr h => exact diagonalCentral_atReal r h.some (hv h.some)
  · rintro (rfl | rfl)
    · refine ⟨1, ?_⟩
      rw [map_one]
      exact funext fun i => map_one (mapTorus (embedding r i) d)
    · obtain ⟨x, hx⟩ := hilbertMap_surjective (torusMinusOne d)
      exact ⟨x, by rw [hx, atReal_minusOne]⟩

variable {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (π : H → J)

include hz in
theorem centralLifts_iff :
    (∃ x : H → (Extension d)ˣ, ∀ k, atReal r (hilbertMap d (x k)) = z (π k)) ↔
      ∀ k, DiagonalCentral (z (π k)) := by
  constructor
  · rintro ⟨x, hx⟩ k
    exact (centralLift_iff r (hz (π k))).mp ⟨x k, hx k⟩
  · intro h
    exact Classical.axiomOfChoice fun k => (centralLift_iff r (hz (π k))).mpr (h k)

omit [Fact (¬ IsSquare d)] in
theorem card_used_le_two [Fintype H] [DecidableEq J] (hinj : Function.Injective z)
    (h : ∀ k, DiagonalCentral (z (π k))) : (Finset.univ.image π).card ≤ 2 := by
  classical
  rw [← Finset.card_image_of_injective _ hinj]
  refine le_trans (Finset.card_le_card (t := {1, fun i => torusMinusOne (radicands r d i)}) ?_)
    Finset.card_le_two
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact h k

attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable [∀ i, Fact (¬ IsSquare (radicands r d i))] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype H] {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (A : Measures hz) (c : H → LocalRow d W →₀ ℂ)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))

/-- One source family for every normalized comparison and every lift of the indicated targets. -/
def UniformFiniteOrbitInterpolation (q : J → (I → Bool) → LocalRow d W →₀ ℂ) : Prop :=
  ∀ (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ), (∀ i, θ i (torusMinusOne _) = -1) →
  ∀ (T : Finset (FinitePlace K)) (V : Set (Coordinates T)) (w : FinitePoints d T),
    V ∈ 𝓝 (localCoords w) →
  ∀ ξ : HeckeCharacter (Extension d), FiniteNormalization r V θ ξ →
  ∀ (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ),
    (∀ v, atReal r (hilbertMap d (X v)) = v.val) →
    (∀ k, atReal r (hilbertMap d (x k)) = z (π k)) →
    FiniteOrbitInterpolation r θ hz A q c a t ν ξ X x s

variable [NumberField.IsTotallyReal K] [Nonempty I] [DecidableEq J]
  (hr : Function.Surjective r) (hW : IsOpen W) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))

include hr hW hinj hu hν in
theorem existsUnique_uniformFiniteOrbitInterpolation
    (h : ∀ k, DiagonalCentral (z (π k))) :
    ∃! q, UniformFiniteOrbitInterpolation r hz π A c a t ν q := by
  obtain ⟨y, hy⟩ := (centralLifts_iff r hz π).mpr h
  exact existsUnique_finiteOrbitInterpolation r hr hz A c a t ν π hW hinj μ dt hu hν y hy

include hr hW hinj hu hν in
theorem existsUnique_uniformFiniteOrbitInterpolation_iff :
    (∃! q, UniformFiniteOrbitInterpolation r hz π A c a t ν q) ↔
      (∀ k, DiagonalCentral (z (π k))) ∨ IsEmpty (LocalRow d W) := by
  by_cases h : ∀ k, DiagonalCentral (z (π k))
  · exact iff_of_true (existsUnique_uniformFiniteOrbitInterpolation r hz π A c a t ν
      hr hW hinj μ dt hu hν h) (.inl h)
  have hall (q) : UniformFiniteOrbitInterpolation r hz π A c a t ν q := by
    intro θ hs T V w hV ξ hξ X x s hX hx
    exact (h ((centralLifts_iff r hz π).mp ⟨x, hx⟩)).elim
  constructor
  · intro he
    right
    refine ⟨fun w => ?_⟩
    obtain ⟨k, _⟩ := not_forall.mp h
    have heq := he.unique (hall (fun _ _ => 0)) (hall (fun _ _ => Finsupp.single w 1))
    have := congrArg (fun q => q (π k) (fun _ => true) w) heq
    simp at this
  · intro he
    have := he.resolve_left h
    exact ⟨0, hall 0, fun _ _ => Subsingleton.elim _ _⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
