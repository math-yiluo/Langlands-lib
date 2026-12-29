import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticCorrection
import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticComparison

/-! # A common family of singular orbital coefficients for quadratic comparisons -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] [Fintype I]
  {S T : Finset (FinitePlace K)} {W : Set (Coordinates S)}

/-- The complete finite product of a quadratic field character on a principal lift. -/
def finiteCorrection (ξ : HeckeCharacter (Extension d)) (x : (Extension d)ˣ) : ℂˣ :=
  ∏ᶠ u, quadraticFinite d ξ x u

/-- The finite normalization can be tested in a separate neighbourhood of regular samples. -/
def FiniteNormalization (V : Set (Coordinates T))
    (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) (ξ : HeckeCharacter (Extension d)) : Prop :=
  ∀ (v : globalSamples r T d V) (x : (Extension d)ˣ), atReal r (hilbertMap d x) = v.val →
    finiteCorrection ξ x ^ 2 = ∏ i, θ i (v.val i)

variable (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)
  (hs : ∀ i, θ i (torusMinusOne _) = -1)
  {V : Set (Coordinates T)} (w : FinitePoints d T) (hV : V ∈ 𝓝 (localCoords w))
  (hr : Function.Surjective r)

include hs hr in
theorem exists_finiteNormalization [NumberField.IsTotallyReal K] :
    ∃ ξ : HeckeCharacter (Extension d), quadraticReal r d ξ = polarFamily r d θ ∧
      ∀ (T' : Finset (FinitePlace K)) (V' : Set (Coordinates T')), FiniteNormalization r V' θ ξ := by
  obtain ⟨ξ, he, hc⟩ := exists_polarProduct_finite r d θ hr hs
  refine ⟨ξ, he, fun T' V' v y hy => ?_⟩
  rw [finiteCorrection, hc, polarProduct_sq, hy]

variable [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
  (c : H → LocalRow d W →₀ ℂ)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))

/-- Use the same finite character on sample lifts and on the lifted target masses. -/
def FiniteOrbitInterpolation (ξ : HeckeCharacter (Extension d))
    (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ) : Prop :=
  Interpolates (auxiliaryRows r (scaledSample fun v => finiteCorrection ξ (X (index r v)))
    a t ν (principalPairs r ∘ X) (polarFamily_smooth r d θ) (polarFamily r d θ)
      (fun i => (θ i).toMonoidHom) s)
    (finiteAuxiliaryValues r hz A p (fun k => (finiteCorrection ξ (x k) : ℂ) • c k)
      (principalPairs r ∘ x) (polarFamily_smooth r d θ))

variable [NumberField.IsTotallyReal K] [Nonempty I]

include hs hr hV in
theorem finiteOrbitInterpolation_iff (ξ : HeckeCharacter (Extension d))
    (hξ : FiniteNormalization r V θ ξ)
    (X Y : globalSamples r S d W → (Extension d)ˣ) (x y : H → (Extension d)ˣ) (s : I → ℝˣ)
    (hY : ∀ v, atReal r (hilbertMap d (X v)) = atReal r (hilbertMap d (Y v)))
    (hy : ∀ k, atReal r (hilbertMap d (x k)) = atReal r (hilbertMap d (y k))) :
    FiniteOrbitInterpolation r θ hz A p c a t ν ξ X x s ↔
      Interpolates (genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ Y))
        (finiteGenuineValues r hz A p c (principalPairs r ∘ y)) := by
  have hc (l : (Extension d)ˣ) :
      finiteCorrection ξ l * character (polarFamily r d θ) (principalPairs r l) = 1 := by
    rw [finiteCorrection, (quadraticSampleComparison_finite_iff r d θ ξ w hV hr).mp hξ]
    exact polarProduct_cancel r d θ l
  have hm : genuineMass (finiteCorrection ξ) x
      (fun k => (finiteCorrection ξ (x k) : ℂ) • c k) = c := by
    funext k
    rw [genuineMass, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  unfold FiniteOrbitInterpolation
  rw [corrected_interpolation_iff r (polarFamily_smooth r d θ) (finiteCorrection ξ) hc
    a t ν (polarFamily r d θ) (fun i => (θ i).toMonoidHom) s (polarFamily_isChi r d θ hs)
    (polarFamily_parameter r d θ) X hz A p _ x Y y hY hy, hm]

variable [DecidableEq J] (π : H → J) (hW : IsOpen W) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))

include hs hr hV hW hinj hu hν in
theorem finiteOrbitInterpolation_measured_iff (ξ : HeckeCharacter (Extension d))
    (hξ : FiniteNormalization r V θ ξ)
    (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ)
    (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)
    (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k)) :
    FiniteOrbitInterpolation r θ hz A p c a t ν ξ X x s ↔
      ∀ w', (fun j e => p j e w') = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w') := by
  rw [finiteOrbitInterpolation_iff r θ hs w hV hr hz A p c a t ν ξ hξ X X x x s
    (fun _ => rfl) (fun _ => rfl)]
  unfold finiteGenuineValues
  rw [finite_genuine_iff r hW hz A hinj μ dt t p π c a ν hu hν
    (principalPairs r ∘ X) (principalPairs r ∘ x)
    (fun v => (principalPairs_project r (X v)).trans (hX v))
    (fun k => (principalPairs_project r (x k)).trans (hx k))]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one]

include hr hW hinj hu hν in
/-- The same source coefficients work for all choices satisfying the comparison,
including all real χ-data and all admissible lifts of the central targets. -/
theorem existsUnique_finiteOrbitInterpolation
    (y : H → (Extension d)ˣ) (hy : ∀ k, atReal r (hilbertMap d (y k)) = z (π k)) :
    ∃! q : J → (I → Bool) → LocalRow d W →₀ ℂ,
      ∀ (θ' : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ), (∀ i, θ' i (torusMinusOne _) = -1) →
      ∀ (T' : Finset (FinitePlace K)) (V' : Set (Coordinates T')) (w' : FinitePoints d T'),
        V' ∈ 𝓝 (localCoords w') →
      ∀ ξ : HeckeCharacter (Extension d), FiniteNormalization r V' θ' ξ →
      ∀ (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ),
        (∀ v, atReal r (hilbertMap d (X v)) = v.val) →
        (∀ k, atReal r (hilbertMap d (x k)) = z (π k)) →
        FiniteOrbitInterpolation r θ' hz A q c a t ν ξ X x s := by
  let Y : globalSamples r S d W → (Extension d)ˣ := sampleUnit r
  have hY (v : globalSamples r S d W) : atReal r (hilbertMap d (Y v)) = v.val :=
    (exists_sample_unit r v).choose_spec
  obtain ⟨q, hq, uniq⟩ := existsUnique_finiteGenuine r hW hz A hinj μ dt t π c a ν hu hν
    (principalPairs r ∘ Y) (principalPairs r ∘ y) (sampleUnit_project r)
    (fun k => (principalPairs_project r (y k)).trans (hy k))
  refine ⟨q, ?_, ?_⟩
  · intro θ' hs' T' V' w' hV' ξ hξ X x s hX hx
    exact (finiteOrbitInterpolation_iff r θ' hs' w' hV' hr hz A q c a t ν ξ hξ X Y x y s
      (fun v => (hX v).trans (hY v).symm) (fun k => (hx k).trans (hy k).symm)).mpr hq
  · intro q' hq'
    apply uniq
    let θ' := fun i => continuousInverseRestriction (realChi (radicands r d i))
    have hs' (i : I) : θ' i (torusMinusOne _) = -1 := by
      have hc := realChi_isChi (radicands r d i)
      have he := (polarCharacter_unique _ (θ' i) _ hc).mp
        ((continuousComparison_iff hc (θ' i)).mpr rfl)
      exact (polarCharacter_isChi_iff _ _).mp (he ▸ hc)
    obtain ⟨ξ, _, hξ⟩ := exists_finiteNormalization r θ' hs' hr
    let T' : Finset (FinitePlace K) := ∅
    let w' : FinitePoints d T' := fun _ => 1
    have hV' : Set.univ ∈ 𝓝 (localCoords w') := Filter.univ_mem
    exact (finiteOrbitInterpolation_iff r θ' hs' w' hV' hr hz A q' c a t ν ξ
      (hξ T' Set.univ) Y Y y y 1 (fun _ => rfl) (fun _ => rfl)).mp
        (hq' θ' hs' T' _ w' hV' ξ (hξ T' Set.univ) Y y 1 hY hy)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
