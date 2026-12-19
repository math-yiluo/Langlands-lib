import Langlands.Covering.KazhdanPatterson.KPLeviSlicePullback
import Langlands.Global.Arithmetic.IdeleClassPowerQuotientProfiniteProof

/-! # The determinant class of a covered block modulo powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open Global GeneralLinear NumberField

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {G : Type} [Group G]
  (n : ℕ) (p : G →* AdelicGL K r) (σ : RationalGL K r →* G)

local instance : (powMonoidHom (α := IdeleClasses K) n).range.Normal :=
  ⟨fun a ha b => by rwa [mul_comm b a, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- The class of the determinant in the idele class group modulo degree powers. -/
def blockPowerClass : G →* IdeleClasses K ⧸ (powMonoidHom (α := IdeleClasses K) n).range :=
  (QuotientGroup.mk' (powMonoidHom (α := IdeleClasses K) n).range).comp ((ideleClassMap K).toMonoidHom.comp (determinant.comp p))

theorem mem_blockPowerClass_ker (x : G) : x ∈ (blockPowerClass n p).ker ↔
    ∃ u : IdeleClasses K, u ^ n = ideleClassMap K (determinant (p x)) :=
  QuotientGroup.eq_one_iff (N := (powMonoidHom (α := IdeleClasses K) n).range) (ideleClassMap K (determinant (p x)))

theorem blockPowerClass_ker (hr : 0 < r) (hσ : p.comp σ = AdelicGL.rational K r) :
    (blockPowerClass n p).ker = blockAutomorphicSubgroup n p σ ⊔
      (powMonoidHom (α := Ideles K) n).range.comap (determinant.comp p) := by
  have hd (a : RationalGL K r) : determinant (p (σ a)) = diagonalUnits K (determinant a) := by
    rw [← MonoidHom.comp_apply p σ, hσ, AdelicGL.rational, determinant, Matrix.GeneralLinearGroup.map_det]
    rfl
  apply le_antisymm
  · intro x hx
    obtain ⟨u,hu⟩ := (mem_blockPowerClass_ker n p x).mp hx
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective u
    have he : determinant (p x) * (b ^ n)⁻¹ ∈ principalIdeles K := by
      apply (QuotientGroup.eq_one_iff _).mp
      change ideleClassMap K (determinant (p x) * (b ^ n)⁻¹) = 1
      rw [map_mul, map_inv, map_pow, ← hu]
      exact mul_inv_cancel _
    obtain ⟨a,ha⟩ := he
    let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    obtain ⟨γ,hγ⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin r) a
    refine Subgroup.mem_sup_of_normal_right.mpr ⟨σ γ, Subgroup.mem_sup_right ⟨γ,rfl⟩,
      (σ γ)⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
    refine ⟨b,?_⟩
    change b ^ n = determinant (p ((σ γ)⁻¹ * x))
    change diagonalUnits K a = _ at ha
    change determinant γ = a at hγ
    rw [map_mul, map_inv, map_mul, map_inv, hd, hγ, ha, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel, mul_one]
  · refine sup_le (sup_le ((Subgroup.closure_le _).mpr ?_) ?_) ?_
    · rintro _ ⟨x,_,rfl⟩
      apply (mem_blockPowerClass_ker n p _).mpr
      exact ⟨ideleClassMap K (determinant (p x)),by rw [map_pow, map_pow, map_pow]⟩
    · rintro _ ⟨a,rfl⟩
      apply (mem_blockPowerClass_ker n p _).mpr
      exact ⟨1,by rw [hd, ideleClassMap_diagonalUnits, one_pow]⟩
    · rintro x ⟨b,hb⟩
      apply (mem_blockPowerClass_ker n p _).mpr
      change b ^ n = determinant (p x) at hb
      exact ⟨ideleClassMap K b,by rw [← hb,map_pow]⟩

variable [TopologicalSpace G]

theorem isClosed_blockAutomorphic_sup_power [NeZero n] (hr : 0 < r)
    (hσ : p.comp σ = AdelicGL.rational K r) (hp : Continuous p) :
    IsClosed ((blockAutomorphicSubgroup n p σ ⊔
      (powMonoidHom (α := Ideles K) n).range.comap (determinant.comp p) : Subgroup G) : Set G) := by
  rw [← blockPowerClass_ker n p σ hr hσ]
  have := (ideleClassPowerQuotientProfinite_proof K n (NeZero.pos n)).1
  have hc : Continuous (blockPowerClass n p) := QuotientGroup.continuous_mk.comp
    ((ideleClassMap K).continuous.comp ((AdelicGL.determinant K r).continuous.comp hp))
  exact isClosed_singleton.preimage hc

/-- Realize the power subgroup as the first projection of a closed set of pairs. -/
theorem sigmaCompactSpace_blockPower [SigmaCompactSpace G] [T2Space (Ideles K)]
    (hp : Continuous p) (hsur : Function.Surjective (determinant.comp p)) :
    SigmaCompactSpace ((powMonoidHom (α := Ideles K) n).range.comap (determinant.comp p)) := by
  let d := determinant.comp p
  have hd : Continuous d := (AdelicGL.determinant K r).continuous.comp hp
  let S := {z : G × G | d z.2 ^ n = d z.1}
  have hS : IsClosed S := isClosed_eq ((hd.comp continuous_snd).pow n) (hd.comp continuous_fst)
  have h : IsSigmaCompact S := isSigmaCompact_iff_sigmaCompactSpace.mpr hS.sigmaCompactSpace
  have he : ((powMonoidHom (α := Ideles K) n).range.comap d : Set G) = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨y,rfl⟩ := hsur a
      exact ⟨(x,y),ha,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨d z.2,hz⟩
  apply isSigmaCompact_iff_sigmaCompactSpace.mp
  rw [he]
  exact h.image continuous_fst

end Langlands.KazhdanPatterson
