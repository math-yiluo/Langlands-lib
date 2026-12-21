import Langlands.Covering.KazhdanPatterson.KPTraceCompactTensor
import Langlands.Covering.KazhdanPatterson.KPTraceComplexSymmetry

/-! # Finite translate symmetry on the complex local cover -/

noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson

/-- Polar factors with biinvariance give the one-term translate expansion. -/
theorem HasCompactSymmetry.of_polar {G : Type} [Group G] [TopologicalSpace G]
    (F : G → ℂ) (τ : G ≃ₜ G) (K : Subgroup G) (hr : ∀ x y, τ (x*y) = τ y * τ x)
    (hi : Function.Involutive τ) (hinv : ∀ k ∈ K, τ k = k⁻¹)
    (hp : ∀ g, ∃ k ∈ K, ∃ b : G, τ b = b ∧ g = k*b)
    (hl : ∀ k ∈ K, ∀ g, F (k*g) = F g) (ht : ∀ k ∈ K, ∀ g, F (g*k) = F g) :
    HasCompactSymmetry F := by
  classical
  let D : Subgroup G := ⊥
  have hd (d : D) : d = 1 := Subsingleton.elim _ _
  refine ⟨τ,K,D,⊤,{a | τ a = a},inferInstance,hr,hi,?_,fun _ _ => trivial,?_,bot_le,?_,
    fun _ _ => trivial,fun _ ha => ha,hinv,?_,?_⟩
  · intro g
    obtain ⟨k,hk,b,hb,rfl⟩ := hp g
    rw [hr,hb,hinv _ hk,ht _ (K.inv_mem hk),hl _ hk]
  · intro g
    obtain ⟨k,hk,b,hb,hg⟩ := hp g
    exact ⟨k,hk,b,hb,1,K.one_mem,by rw [mul_one,hg],fun _ => trivial⟩
  · intro a _ d
    rw [hd d, Subgroup.coe_one]
    exact Commute.one_left _
  · intro k hk g
    rw [hl k hk,ht k hk]
  · intro k hk
    refine ⟨fun _ => 1, fun x => ?_,fun _ d _ => ⟨1,by rw [hd d]; simp⟩⟩
    rw [hl _ (K.inv_mem hk), Fintype.sum_unique]
    simp [hd]

namespace KPArchRadial.ComplexPlace
open KTheory NumberField Covering.GenuineAutomorphic Langlands.Archimedean
open _root_.MeasureTheory
open scoped Classical Matrix.Norms.Operator ComplexOrder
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
local notation "p" => (MonoidHom.fst A L).comp (e).toMonoidHom
local notation "τ" => splitAdjoint hv C

/-- The split unitary subgroup, with trivial coefficient in the split model. -/
def splitUnitary : Subgroup E := (p).ker ⊓ (unitaryCompact ℂ r).comap P

local notation "U" => (splitUnitary hv C)

private theorem adjoint_coords (x : E) : p (τ x) = p x ∧ P (τ x) = star (P x) := by
  let j := (e).symm.toMonoidHom.comp ((MonoidHom.inr A L).comp (q).symm.toMonoidHom)
  have hj (g : G) : p (j g) = 1 := by
    change (e ((e).symm (1,(q).symm g))).1 = 1
    rw [MulEquiv.apply_symm_apply]
  have hP (g : G) : P (j g) = g := (q).apply_symm_apply g
  change p (x * (j (P x))⁻¹ * j (star (P x))) = _ ∧
    P (x * (j (P x))⁻¹ * j (star (P x))) = _
  simp only [map_mul,map_inv,hj,hP,inv_one,mul_one,mul_inv_cancel,one_mul,true_and]

private theorem coord_ext {x y : E} (ha : p x = p y) (hg : P x = P y) : x = y :=
  (e).injective (Prod.ext ha ((q).injective hg))

private theorem polar_factors (x : E) : ∃ k ∈ U, ∃ b : E, τ b = b ∧ x = k*b := by
  obtain ⟨a,b,_,_,ha,hb,hx⟩ := Group.InternalPolarFactors.exists_unitary_posDef_factors ⊤
    ⟨∅,by simp⟩ (fun _ _ => trivial) (P x) (by trivial)
  let k := (e).symm (1,(q).symm a)
  have hk : p k = 1 := by
    change (e ((e).symm (1,(q).symm a))).1 = 1
    rw [MulEquiv.apply_symm_apply]
  have hP : P k = a := (q).apply_symm_apply a
  have hv' : P (k⁻¹*x) = b := by rw [map_mul,map_inv,hP,hx,inv_mul_cancel_left]
  refine ⟨k,⟨hk,show P k ∈ unitaryCompact ℂ r by rw [hP]; exact ha⟩,k⁻¹*x,?_,
    (mul_inv_cancel_left _ _).symm⟩
  apply coord_ext hv C (adjoint_coords hv C _).1
  rw [(adjoint_coords hv C _).2,hv']
  exact Units.ext hb.isHermitian.star_eq

theorem coverTest_compactSymmetry {f : G → ℂ} (hf : BiUnitary f) : letI := C.topology w
    HasCompactSymmetry (coverTest hv C f) := by
  let := C.topology w
  have hi (x : E) : τ (τ x) = x := by
    apply coord_ext hv C
    · rw [(adjoint_coords hv C _).1, (adjoint_coords hv C _).1]
    · rw [(adjoint_coords hv C _).2, (adjoint_coords hv C _).2,star_star]
  let σ : E ≃ₜ E := ⟨⟨τ,τ,hi,hi⟩,continuous_splitAdjoint hv C,continuous_splitAdjoint hv C⟩
  have hχ (k : E) (hk : k ∈ U) : phase hv C k = 1 := by
    change C.ε.val⁻¹ (p k) = 1
    rw [show p k = 1 from hk.1,map_one]
  refine HasCompactSymmetry.of_polar _ σ U ?_ hi ?_ (polar_factors hv C) ?_ ?_
  · intro x y
    change τ (x*y) = τ y * τ x
    apply coord_ext hv C
    · simp only [(adjoint_coords hv C _).1,map_mul,mul_comm]
    · simp only [(adjoint_coords hv C _).2,map_mul,star_mul]
  · intro k hk
    change τ k = k⁻¹
    apply coord_ext hv C
    · rw [(adjoint_coords hv C _).1,map_inv,show p k = 1 from hk.1,inv_one]
    · rw [(adjoint_coords hv C _).2,map_inv]
      exact eq_inv_of_mul_eq_one_left (Units.ext ((mem_unitaryCompact_iff ℂ r (P k)).mp hk.2))
  · intro k hk g
    rw [coverTest,coverTest,map_mul,map_mul,hχ k hk,one_mul,hf.2 _ ⟨_,hk.2⟩]
  · intro k hk g
    rw [coverTest,coverTest,map_mul,map_mul,hχ k hk,mul_one,hf.1 _ ⟨_,hk.2⟩]

theorem coverPower_compactSymmetry [MeasurableSpace (GeneralLinear r ℂ)]
    [BorelSpace (GeneralLinear r ℂ)] (μ : Measure (GeneralLinear r ℂ)) [μ.IsHaarMeasure]
    (R : ℝ) (m : ℕ) : letI := C.topology w
    HasCompactSymmetry (coverPower hv C μ R m) := by
  have h := (biUnitary_radialTarget r R).powers μ m
  apply coverTest_compactSymmetry
  exact ⟨fun g u => congrArg (_ * ·) (h.1 g u),fun g u => congrArg (_ * ·) (h.2 g u)⟩

end KPArchRadial.ComplexPlace
end Langlands.KazhdanPatterson
