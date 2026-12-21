import Langlands.Covering.KazhdanPatterson.KPArchSmoothMatching
import Langlands.Covering.KazhdanPatterson.KPArchJointCenter
import Langlands.Covering.KazhdanPatterson.KPArchPlaceFactors

/-! # Smooth radial representatives for joint spherical tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Global.ArchimedeanGL Function
open private prod_slice from Langlands.Covering.KazhdanPatterson.KPArchJointCenter

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜) {n : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "A" => ArchimedeanGL K 2
local notation "J" => 𝓘(ℝ, ArchimedeanMatrix K 2)
local notation "e" => archimedeanGLCoordinates K 2

variable (K) in
/-- Completion matrices of an invertible matrix in mixed coordinates. -/
def mixedTuple : A ≃ₜ* (∀ v : I, (L) v) := (e).symm.trans (jointCoordinates K)

theorem modelIso_mixedTuple (g : A) :
    modelIso P (mixedTuple K g P.place) = readPlace P g := by
  obtain ⟨x, rfl⟩ := (e).surjective g
  change modelIso P (jointCoordinates K ((e).symm (e x)) P.place) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  cases P <;> rfl

theorem mixedTuple_inclusion (x : GeneralLinear 2 𝕜) :
    mixedTuple K (P.mixedInclusion 2 x) = Pi.mulSingle P.place ((modelIso P).symm x) := by
  funext v
  by_cases h : v = P.place
  · subst v
    apply (modelIso P).injective
    rw [modelIso_mixedTuple, readPlace_inclusion, Pi.mulSingle_eq_same,
      ContinuousMulEquiv.apply_symm_apply]
  rw [Pi.mulSingle_eq_of_ne h, ← P.coordinates_infinite_inclusion]
  change jointCoordinates K ((e).symm ((e) _)) v = 1
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact P.completionComponent_inclusion_of_ne x h

/-- The root representative in each completion, in the coordinates of `mixedTuple`. -/
def placeRoot (n : ℕ) (v : I) (g : A) : (L) v :=
  if hv : v.IsReal then (realLinearIso hv).symm (radialRoot n (readPlace (.ofIsReal hv) g))
  else let hw := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv
       (complexLinearIso hw).symm (radialRoot n (readPlace (.ofIsComplex hw) g))

theorem placeRoot_model (n : ℕ) (g : A) : placeRoot n P.place g =
    (modelIso P).symm (radialRoot n (readPlace P g)) := by
  cases P with
  | ofIsReal hv => simp only [placeRoot, ArchimedeanPlaceModel.place, dite_eq_left hv]; rfl
  | ofIsComplex hv =>
    simp only [placeRoot, ArchimedeanPlaceModel.place,
      dite_eq_right (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hv)]; rfl

private theorem smooth_single_root_model (hn : 0 < n) :
    ContMDiff J J ∞ (fun g : A => (mixedTuple K).symm (Pi.mulSingle P.place (placeRoot n P.place g))) := by
  simp_rw [placeRoot_model P, ← mixedTuple_inclusion P, ContinuousMulEquiv.symm_apply_apply]
  exact P.contMDiff_mixedInclusion.comp ((smooth_radialRoot hn).comp (smooth_readPlace P))

/-- Simultaneous smooth choice of the root double cosets in mixed coordinates. -/
def mixedRoot (n : ℕ) (g : A) : A := (mixedTuple K).symm (fun v => placeRoot n v g)

theorem smooth_mixedRoot (hn : 0 < n) : ContMDiff J J ∞ (mixedRoot (K := K) n) := by
  have hs (v : I) : ContMDiff J J ∞
      (fun g : A => (mixedTuple K).symm (Pi.mulSingle v (placeRoot n v g))) := by
    rcases v.isReal_or_isComplex with hv | hv
    · exact smooth_single_root_model (.ofIsReal hv) hn
    · exact smooth_single_root_model (.ofIsComplex hv) hn
  let t := fun (s : Finset I) (g : A) (v : I) => if v ∈ s then placeRoot n v g else 1
  have h (s : Finset I) : ContMDiff J J ∞ (fun g => (mixedTuple K).symm (t s g)) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 (g : A) : t ∅ g = 1 := by funext v; simp [t]
      simp_rw [h0]
      exact contMDiff_const
    | @insert i s hi ih =>
      have h1 (g : A) : t (insert i s) g = Pi.mulSingle i (placeRoot n i g) * t s g := by
        funext v
        by_cases hv : v = i
        · subst v; simp [t, hi]
        · simp [t, hv]
      simp_rw [h1, map_mul]
      exact (hs i).mul ih
  unfold mixedRoot
  simpa only [t, Finset.mem_univ, ite_true] using h Finset.univ

variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ 2 c} {he : Even n}

private theorem RadialModel.eval_root {T : MatchingOperator P.place C he} (h : RadialModel P T)
    {f : (L) P.place → ℂ} (hf : BiUnitaryIn (modelIso P) f) (g : A) :
    f (T.point (mixedTuple K g P.place)) = f (placeRoot n P.place g) := by
  rw [h.1, modelIso_mixedTuple, placeRoot_model]
  exact (radialRoot_eq_radialRep (NeZero.pos n) (f := f ∘ (modelIso P).symm) hf (readPlace P g)).symm

theorem eval_mixedRoot (T : ∀ v : I, MatchingOperator v C he)
    (hT : ∀ v, HasRadialModel (T v)) {f : (∀ v : I, (L) v) → ℂ} (hf : IsJointSphericalTest f) (g : A) :
    f (fun v => (T v).point (mixedTuple K g v)) = f (mixedTuple K (mixedRoot n g)) := by
  rw [mixedRoot, ContinuousMulEquiv.apply_symm_apply]
  have h (v : I) (a : ∀ i : I, (L) i) :
      f (update a v ((T v).point (mixedTuple K g v))) = f (update a v (placeRoot n v g)) := by
    rcases v.isReal_or_isComplex with hv | hv
    · exact RadialModel.eval_root (.ofIsReal hv) ((hT v).1 hv) (f := fun x => f (update a v x))
        ((hf.2.2 v a).2.2.1 hv) g
    · exact RadialModel.eval_root (.ofIsComplex hv) ((hT v).2 hv) (f := fun x => f (update a v x))
        ((hf.2.2 v a).2.2.2 hv) g
  simpa using prod_slice f (fun v => (T v).point (mixedTuple K g v)) (fun v => placeRoot n v g)
    (fun _ => 1) (fun _ => 1) (fun v a => congrArg ((1 : ℂ) * ·) (h v a))

end Langlands.KazhdanPatterson.KPArchRadial
