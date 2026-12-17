import Langlands.Covering.KazhdanPatterson.KPTraceLevelCorrection
import Langlands.Covering.KazhdanPatterson.KPRecognition
import Langlands.Covering.KazhdanPatterson.KPMeticFactor

/-! # Correction of a block lift by a coefficient character -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension (inl)
open private coeff_surjective from Langlands.Covering.KazhdanPatterson.KPTraceLevelCorrection
open private extend_metic_character from Langlands.Covering.KazhdanPatterson.KPMeticFactor
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] {n : ℕ} [NeZero n]
  {L G H : Type} [Group L] [Group G] [Group H] {D : Type} [CommGroup D]
local notation "A" => rootsOfUnity n K

/-- Extend a coefficient character through a homomorphism into an abelian group,
requiring the extension to kill a given subgroup containing all degree powers. -/
theorem exists_coefficient_extension (hζ : (primitiveRoots n K).Nonempty)
    (ε : FaithfulCoefficientCharacter A) (d : L →* D) (J : Subgroup D)
    (hp : ∀ x : D, x ^ n ∈ J) (θ : L →* A) (hθ : ∀ x, d x ∈ J → θ x = 1) :
    ∃ δ : D →* A, J ≤ δ.ker ∧ ∀ x, δ (d x) = θ x := by
  let q := QuotientGroup.mk' J
  have hk : (q.comp d).ker ≤ (ε.val.comp θ).ker := by
    intro x hx
    change ε.val (θ x) = 1
    rw [hθ x ((QuotientGroup.eq_one_iff _).mp hx), map_one]
  obtain ⟨χ,hχ⟩ := extend_metic_character mul_comm (q.comp d) (ε.val.comp θ) hk
  let ψ := χ.comp q
  have hJ (x : D) (hx : x ∈ J) : ψ x = 1 := by
    have he : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [show ψ x = χ (q x) from rfl,he,map_one]
  have hpow (x : D) : ψ x ^ n = 1 := (map_pow ψ x n).symm.trans (hJ _ (hp x))
  choose f hf using fun x => coeff_surjective hζ ε (ψ x) (hpow x)
  let δ : D →* A := MonoidHom.mk' f fun x y => ε.property (by
    rw [map_mul ε.val,hf,hf,hf,map_mul])
  have he (x : D) : ε.val (δ x) = ψ x := hf x
  exact ⟨δ,fun x hx => ε.property ((he x).trans ((hJ x hx).trans (map_one ε.val).symm)),
    fun x => ε.property ((he _).trans (hχ x))⟩

variable (σ : CentralTwoCocycle H ↥(rootsOfUnity n K))
variable (f : G →* σ.Extension) (d : G →* D)

/-- Multiplication of a lift by a character of the abelian coordinate. -/
def correctedLift (δ : D →* A) : G →* σ.Extension where
  toFun x := inl σ (δ (d x)) * f x
  map_one' := by simp
  map_mul' x y := by
    have hc := Subgroup.mem_center_iff.mp (σ.inl_mem_center (δ (d y))) (f x)
    rw [map_mul,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc (inl σ (δ (d y))),
      ← hc,mul_assoc]

omit [NeZero n] in
@[simp] theorem correctedLift_right (δ : D →* A) (x : G) :
    (correctedLift σ f d δ x).right = (f x).right := one_mul _

omit [NeZero n] in
theorem correctedLift_eq (δ : D →* A) {x : G} (h : δ (d x) = 1) :
    correctedLift σ f d δ x = f x := by
  change inl σ (δ (d x)) * f x = _
  rw [h,map_one,one_mul]

/-- Match another lift on a prescribed source map while fixing the entire
inverse image of the subgroup where the lifts already agree. -/
theorem exists_correctedLift (hζ : (primitiveRoots n K).Nonempty)
    (ε : FaithfulCoefficientCharacter A) (J : Subgroup D) (hp : ∀ x : D, x ^ n ∈ J)
    (j : L →* G) (g : L →* σ.Extension) (h : ∀ x, (f (j x)).right = (g x).right)
    (he : ∀ x, d (j x) ∈ J → f (j x) = g x) :
    ∃ δ : D →* A, J ≤ δ.ker ∧ ∀ x, correctedLift σ f d δ (j x) = g x := by
  let θ := CentralTwoCocycle.leftRatioHom σ (f.comp j) g h
  have ht (x : L) (hx : (d.comp j) x ∈ J) : θ x = 1 := by
    change (g x).left / (f (j x)).left = 1
    rw [he x hx,div_self']
  obtain ⟨δ,hδ,hd⟩ := exists_coefficient_extension hζ ε (d.comp j) J hp θ ht
  refine ⟨δ,hδ,fun x => NormalizedTwoCocycle.Extension.ext ?_ ((correctedLift_right _ _ _ _ _).trans (h x))⟩
  change δ ((d.comp j) x) * (f (j x)).left * σ (1,(f (j x)).right) = (g x).left
  rw [hd,NormalizedTwoCocycle.one_left,mul_one]
  exact div_mul_cancel _ _

end Langlands.KazhdanPatterson
