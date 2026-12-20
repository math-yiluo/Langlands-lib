import Langlands.Endoscopy.Tempered.ResidualDescentStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityProof

/-! # Involutive extensions on the connected residual summands -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet

universe u v w i g r o j t

section Summand

variable {G : Type*} [Group G] {H : Subgroup G} {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {π : Representation ℂ G X} {σ : Representation ℂ H Y} {ρ : Representation ℂ H Z}

/-- Let `i` and `q` realize `σ` as a summand of the restriction of `π` to `H`,
and suppose that the idempotent `i q` commutes with the involution `π ε`.
The compression `q π(ε) i`, transported along `e : σ ≅ ρ`, is an involutive
extension of `ρ` for the automorphism `θ` of `H` given by conjugation by `ε`. -/
theorem exists_summandExtension (θ : H ≃* H) (ε : G)
    (hθ : ∀ h : H, (θ h : G) = ε * h * ε⁻¹) (hε : ε ^ 2 = 1)
    (i : Representation.IntertwiningMap σ (π.comp H.subtype))
    (q : Representation.IntertwiningMap (π.comp H.subtype) σ)
    (hqi : ∀ y, q (i y) = y) (hc : ∀ v, i (q (π ε v)) = π ε (i (q v)))
    (e : σ.Equiv ρ) :
    ∃ T : ρ.Equiv (ρ.comp θ.toMonoidHom),
      (∀ z, T z = e (q (π ε (i (e.symm z))))) ∧ ∀ z, T (T z) = z := by
  have twice : ∀ v, π ε (π ε v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, ← sq, hε, map_one, Module.End.one_apply]
  let L : Z →ₗ[ℂ] Z := e.toLinearMap ∘ₗ q.toLinearMap ∘ₗ π ε ∘ₗ i.toLinearMap ∘ₗ
    e.symm.toLinearMap
  have hL : ∀ z, L z = e (q (π ε (i (e.symm z)))) := fun z => rfl
  have inv : Function.Involutive L := by
    intro z
    rw [hL, hL, Representation.Equiv.symm_apply_apply, hc, twice, hqi, hqi,
      Representation.Equiv.apply_symm_apply]
  have conj : ∀ (h : H) v, π ε (π (h : G) v) = π (θ h : G) (π ε v) := by
    intro h v
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hθ,
      inv_mul_cancel_right]
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofInvolutive L inv) fun h => ?_,
    fun z => rfl, fun z => inv z⟩
  ext z
  change L (ρ h z) = ρ (θ h) (L z)
  have h₁ : e.symm (ρ h z) = σ h (e.symm z) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap h z
  have h₂ : ∀ y, i (σ h y) = π (h : G) (i y) := fun y =>
    Representation.IntertwiningMap.isIntertwining _ _ i h y
  have h₃ : ∀ v, q (π (θ h : G) v) = σ (θ h) (q v) := fun v =>
    Representation.IntertwiningMap.isIntertwining _ _ q (θ h) v
  have h₄ : ∀ y, e (σ (θ h) y) = ρ (θ h) (e y) := fun y =>
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (θ h) y
  rw [hL, hL, h₁, h₂, conj, h₃, h₄]

end Summand

/-- For every choice of splittings, tags and picked occurrences, the compressions
of the paired involution give the extensions, the signs and the restriction. -/
theorem residualDescent : ResidualDescentStatement.{u,v,w,i,g,r,o,j,t} := by
  intro W _ _ K B x hP hlabel s ε θ hcomp hθ hadm S J _ V _ _ ρ tag pick hS hpick
  have nat := residualNaturality B x hlabel s ε hcomp
  have natp : ∀ a b (f : Representation.IntertwiningMap (residualRep B x a) (residualRep B x b)) v,
      f (B.sign x a s • packetRep B x a ε v) = B.sign x b s • packetRep B x b ε (f v) :=
    fun a b f v => LinearMap.congr_fun (nat a b f) v
  have hε : ε ^ 2 = 1 := by
    rcases hcomp with ⟨-, rfl⟩ | ⟨-, -, -, -, -, e, -, -, he2, hεe⟩
    · exact one_pow 2
    · rw [hεe]
      split_ifs
      exacts [one_pow 2, he2]
  have hsq : ∀ b, B.sign x b s * B.sign x b s = 1 := fun b => by
    rcases hP.2 b s with h | h <;> rw [h] <;> norm_num
  have hne : ∀ b, B.sign x b s ≠ 0 := fun b h => by
    have := hsq b
    rw [h, zero_mul] at this
    exact zero_ne_one this
  let u : (B.packet x).Occ → ℂˣ := fun b => ⟨B.sign x b s, B.sign x b s, hsq b, hsq b⟩
  have hu : ∀ b, ((u b : ℂˣ) : ℂ) = B.sign x b s := fun b => rfl
  have hS' : ∀ d b k, tag b k = d → Nonempty (((S b).rep k).Equiv (ρ d)) := by
    rintro d b k rfl
    exact hS b k
  let E : ∀ d, ((S (pick d).1).rep (pick d).2).Equiv (ρ d) := fun d =>
    (hS' d _ _ (hpick d)).some
  have stable : ∀ b k v, (S b).inc k ((S b).proj k (packetRep B x b ε v)) =
      packetRep B x b ε ((S b).inc k ((S b).proj k v)) := by
    intro b k v
    have h := natp b b (((S b).inc k).comp ((S b).proj k)) v
    simp only [Representation.IntertwiningMap.comp_apply, map_smul] at h
    exact smul_right_injective _ (hne b) h
  have ext := fun d => exists_summandExtension θ ε hθ hε ((S (pick d).1).inc (pick d).2)
    ((S (pick d).1).proj (pick d).2) ((S (pick d).1).retract (pick d).2)
    (stable (pick d).1 (pick d).2) (E d)
  choose T hT hTT using ext
  have univ : ∀ d b (f : (ρ d).IntertwiningMap (residualRep B x b)) z,
      f ((u (pick d).1 : ℂ) • T d z) = B.sign x b s • packetRep B x b ε (f z) := by
    intro d b f z
    let g := f.comp ((E d).toIntertwiningMap.comp ((S (pick d).1).proj (pick d).2))
    have h := natp (pick d).1 b g ((S (pick d).1).inc (pick d).2 ((E d).symm z))
    simp only [g, Representation.IntertwiningMap.comp_apply, map_smul,
      Representation.Equiv.coe_toIntertwiningMap, (S (pick d).1).retract,
      Representation.Equiv.apply_symm_apply] at h
    rw [hT, hu, map_smul]
    exact h
  let R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s ε ρ (fun d => u (pick d).1) T :=
    { acts := hθ
      adm := hadm
      I := fun b => (S b).I
      Y := fun b k => (S b).V k
      σ := fun b k => (S b).rep k
      admissible := fun b k => (S b).adm k
      inc := fun b k => (S b).inc k
      proj := fun b k => (S b).proj k
      resolve := fun b => by
        ext y
        rw [LinearMap.sum_apply]
        exact (S b).total y
      tag := fun b k => some (tag b k)
      exchanged := fun b k h => (Option.some_ne_none _ h).elim
      fixed := fun b k d h => by
        obtain ⟨e⟩ := hS' d b k (Option.some_inj.mp h)
        refine ⟨e, u (pick d).1 * u b, ?_, ?_⟩
        · rw [Units.val_mul, hu b, mul_left_comm, hsq, mul_one]
        · ext z
          have h₁ := univ d b (((S b).inc k).comp e.symm.toIntertwiningMap) z
          have h₂ := congrArg (fun y => B.sign x b s • e ((S b).proj k y)) h₁
          simp only [Representation.IntertwiningMap.comp_apply, map_smul,
            Representation.Equiv.coe_toIntertwiningMap, (S b).retract,
            Representation.Equiv.apply_symm_apply, smul_smul, hsq, one_smul] at h₂
          rw [LinearEquiv.conj_apply_apply, LinearMap.smul_apply, Units.val_mul, hu b,
            mul_comm]
          exact h₂.symm }
  refine ⟨fun d => u (pick d).1, T, R, fun b => ⟨_root_.Equiv.refl _, fun k => rfl⟩,
    fun b k y => (S b).retract k y, fun d => ?_, fun d => ⟨rfl, ?_, ?_, ?_⟩⟩
  · simp only [residualWeight, R, Option.some.injEq]
  · ext z
    rw [pow_two, Module.End.mul_apply, Representation.Equiv.coe_toLinearMap, hTT,
      Module.End.one_apply]
  · intro h1
    ext z
    rw [Representation.Equiv.coe_toLinearMap, hT, h1, map_one, Module.End.one_apply,
      (S (pick d).1).retract, Representation.Equiv.apply_symm_apply, Module.End.one_apply]
  · intro b f
    ext z
    exact univ d b f z

end Langlands.Endoscopy.Tempered
