import Langlands.Covering.KazhdanPatterson.KPTraceSphericalSmoothing
import Langlands.Covering.KazhdanPatterson.KPArchComplexPowerMatch
import Langlands.Group.InternalPolarFactors

/-! # Symmetry of the complex covering tests -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

/-- Separate symmetries at the factors give a symmetry of the product test. -/
theorem HasSphericalSymmetry.prod {ι : Type} [Fintype ι] {G : ι → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] {f : ∀ i, G i → ℂ}
    (h : ∀ i, HasSphericalSymmetry (f i)) :
    HasSphericalSymmetry (fun x : ∀ i, G i => ∏ i, f i (x i)) := by
  choose τ hm hi hf ht using h
  refine ⟨Homeomorph.piCongrRight τ, fun x y => funext (fun i => hm i (x i) (y i)),
    fun x => funext (fun i => hi i (x i)), fun x => Finset.prod_congr rfl (fun i _ => hf i (x i)), ?_⟩
  intro x
  choose a b he ha hb using fun i => ht i (x i)
  exact ⟨a,b,funext he,fun y => Finset.prod_congr rfl (fun i _ => ha i (y i)),
    fun y => Finset.prod_congr rfl (fun i _ => hb i (y i))⟩

theorem HasSphericalSymmetry.const_mul {G : Type} [Group G] [TopologicalSpace G]
    {f : G → ℂ} (h : HasSphericalSymmetry f) (c : ℂ) :
    HasSphericalSymmetry (fun x => c * f x) := by
  obtain ⟨τ,hm,hi,hf,ht⟩ := h
  refine ⟨τ,hm,hi,fun x => congrArg (c * ·) (hf x),fun x => ?_⟩
  obtain ⟨a,b,he,ha,hb⟩ := ht x
  exact ⟨a,b,he,fun y => congrArg (c * ·) (ha y),fun y => congrArg (c * ·) (hb y)⟩

namespace KPArchRadial.ComplexPlace
open KTheory NumberField Covering.GenuineAutomorphic Langlands.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open _root_.MeasureTheory
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "L" => GeneralLinear r (placeCompletion K w)
local notation "G" => GeneralLinear r ℂ
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "A" => rootsOfUnity n K
local notation "P" => project hv C
local notation "q" => kpComplexPlaceLinearEquiv hv r
local notation "e" => splitEquiv hv C

open scoped ComplexOrder in
private theorem star_double_coset (g : G) :
    ∃ a : unitaryCompact ℂ r, star g = a.val * g * a.val := by
  obtain ⟨k,b,_,_,hk,hb,rfl⟩ := Group.InternalPolarFactors.exists_unitary_posDef_factors ⊤
    ⟨∅,by simp⟩ (fun _ _ => trivial) g (by trivial)
  have hbk : star b = b := Units.ext hb.isHermitian.star_eq
  have hkk : star k * k = 1 := Units.ext hk.1
  refine ⟨⟨star k,Unitary.star_mem hk⟩, ?_⟩
  change star (k * b) = star k * (k * b) * star k
  rw [star_mul,hbk,← mul_assoc,hkk,one_mul]

private def splitSection : G →* E :=
  (e).symm.toMonoidHom.comp ((MonoidHom.inr A L).comp (q).symm.toMonoidHom)
local notation "j" => splitSection hv C
local notation "p" => (MonoidHom.fst A L).comp (e).toMonoidHom

private theorem splitSection_fst (x : G) : p (j x) = 1 := by
  change (e ((e).symm (1,(q).symm x))).1 = 1
  rw [MulEquiv.apply_symm_apply]

private theorem splitSection_project (x : G) : P (j x) = x :=
  (q).apply_symm_apply x

private theorem split_ext {x y : E} (ha : p x = p y) (hg : P x = P y) : x = y :=
  (e).injective (Prod.ext ha ((q).injective hg))

/-- Conjugate transpose of the matrix coordinate, fixing the split coefficient. -/
def splitAdjoint (x : E) : E := x * (j (P x))⁻¹ * j (star (P x))
local notation "τ" => splitAdjoint hv C

private theorem splitAdjoint_fst (x : E) : p (τ x) = p x := by
  rw [splitAdjoint, map_mul, map_mul, map_inv, splitSection_fst, splitSection_fst,
    inv_one, mul_one, mul_one]

private theorem splitAdjoint_project (x : E) : P (τ x) = star (P x) := by
  rw [splitAdjoint, map_mul, map_mul, map_inv, splitSection_project, splitSection_project,
    mul_inv_cancel, one_mul]

theorem continuous_splitAdjoint : letI := C.topology w
    Continuous τ := by
  let := C.topology w
  let := C.group w
  have hc : Continuous j := continuous_lift_of_isLocalHomeomorph (C.proj w)
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (S).ker_projection_le_center ((S).ker_projection_pow n (fun a => Subtype.ext a.property))
    (q).symm.toMonoidHom (linearModel hv r).symm.continuous j (fun _ => rfl)
  have hp : Continuous P := (project_local hv C).continuous
  exact (continuous_id.mul (hc.comp hp).inv).mul (hc.comp hp.star)

theorem coverTest_symmetry {f : G → ℂ} (hf : BiUnitary f) : letI := C.topology w
    HasSphericalSymmetry (coverTest hv C f) := by
  let := C.topology w
  have hi (x : E) : τ (τ x) = x := by
    apply split_ext hv C
    · rw [splitAdjoint_fst, splitAdjoint_fst]
    · rw [splitAdjoint_project, splitAdjoint_project, star_star]
  let σ : E ≃ₜ E := ⟨⟨τ,τ,hi,hi⟩,continuous_splitAdjoint hv C,continuous_splitAdjoint hv C⟩
  refine ⟨σ,?_,hi,?_,?_⟩
  · intro x y
    change τ (x*y) = τ y * τ x
    apply split_ext hv C
    · rw [splitAdjoint_fst,map_mul,map_mul,splitAdjoint_fst,splitAdjoint_fst,mul_comm]
    · rw [splitAdjoint_project,map_mul,map_mul,splitAdjoint_project,splitAdjoint_project,star_mul]
  · intro x
    change (C.ε.val⁻¹ (p (τ x)) : ℂ) * f (P (τ x)) = (C.ε.val⁻¹ (p x) : ℂ) * f (P x)
    obtain ⟨a,ha⟩ := star_double_coset (P x)
    rw [splitAdjoint_fst,splitAdjoint_project,ha,hf.1,hf.2]
  · intro x
    obtain ⟨a,ha⟩ := star_double_coset (P x)
    have hχ : phase hv C (j a.val) = 1 := by
      change C.ε.val⁻¹ (p (j a.val)) = 1
      rw [splitSection_fst,map_one]
    refine ⟨j a.val,j a.val,?_,?_,?_⟩
    · change τ x = _
      apply split_ext hv C
      · rw [splitAdjoint_fst,map_mul,map_mul,splitSection_fst,one_mul,mul_one]
      · rw [splitAdjoint_project,map_mul,map_mul,splitSection_project,ha]
    · intro y
      rw [coverTest,coverTest,map_mul,map_mul,hχ,mul_one,splitSection_project,hf.1]
    · intro y
      rw [coverTest,coverTest,map_mul,map_mul,hχ,one_mul,splitSection_project,hf.2]

variable [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [μ.IsHaarMeasure]

theorem coverPower_symmetry (R : ℝ) (m : ℕ) : letI := C.topology w
    HasSphericalSymmetry (coverPower hv C μ R m) := by
  have h := (biUnitary_radialTarget r R).powers μ m
  apply coverTest_symmetry
  exact ⟨fun g u => congrArg (_ * ·) (h.1 g u),fun g u => congrArg (_ * ·) (h.2 g u)⟩

end KPArchRadial.ComplexPlace
end Langlands.KazhdanPatterson
