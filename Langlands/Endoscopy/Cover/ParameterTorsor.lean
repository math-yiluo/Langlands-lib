import Langlands.Endoscopy.Cover.GenuineCorrespondence
import Langlands.Endoscopy.Cover.LGroupProof

/-! # Comparing the two torsors over the ordinary torus correspondence -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open NormalizedTwoCocycle.Extension

universe u v w z

namespace ParameterTorsor

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} {t : TwoCocycle ρ}
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}

/-- The ratio of two lifts has no twisting in its differential. -/
def ratio (b φ : ParameterLift t q) : ordinaryCocycles ρ q :=
  ⟨(liftCoordinate t q φ).val / (liftCoordinate t q b).val, by
    intro w v
    simp only [ContinuousMap.div_apply, (liftCoordinate t q φ).property,
      (liftCoordinate t q b).property, smul_div', mul_div_mul_right_eq_div, div_mul_div_comm]⟩

theorem ratio_apply (b φ : ParameterLift t q) (w : W) :
    (ratio b φ).val w = (φ.val w).left / (b.val w).left := rfl

/-- Ordinary cocycles act by multiplication of left coordinates. -/
def twist (b : ParameterLift t q) (c : ordinaryCocycles ρ q) : ParameterLift t q :=
  liftCochain t q ⟨(liftCoordinate t q b).val * c.val, by
    intro w v
    simp only [ContinuousMap.mul_apply, (liftCoordinate t q b).property, c.property w v, smul_mul']
    ac_rfl⟩

theorem ratio_twist (b φ : ParameterLift t q) (c : ordinaryCocycles ρ q) :
    ratio b (twist φ c) = ratio b φ * c := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro w
  exact (div_mul_eq_mul_div _ _ _).symm

theorem ext {φ ψ : ParameterLift t q} (h : ∀ w, (φ.val w).left = (ψ.val w).left) : φ = ψ := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro w
  exact NormalizedTwoCocycle.Extension.ext (h w) ((φ.property w).trans (ψ.property w).symm)

variable {S : Type w} [CommGroup S] [TopologicalSpace S]
    {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)}

theorem ratio_eq_iff (hL : IsOrdinaryTorusLLC ρ q L) (b φ ψ : ParameterLift t q) :
    L (ratio b φ) = L (ratio b ψ) ↔ DualConjugate t q φ ψ := by
  have he := boundary_iff_conjugate t q ((parameterEquiv t q).symm φ) ((parameterEquiv t q).symm ψ)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  rw [← he, hL.2.1]
  refine exists_congr fun a => forall_congr' fun w => ?_
  rw [ratio_apply, ratio_apply, ← mul_div_assoc, div_mul_eq_mul_div, div_left_inj]
  rfl

/-- A base lift identifies conjugacy classes with ordinary characters. -/
theorem classEquiv (hL : IsOrdinaryTorusLLC ρ q L) (b : ParameterLift t q) :
    ∃ E : ParameterClasses t q ≃ (S →ₜ* ℂˣ), ∀ φ, E (Quot.mk _ φ) = L (ratio b φ) := by
  let g : ParameterClasses t q → (S →ₜ* ℂˣ) :=
    Quot.lift (fun φ => L (ratio b φ)) (fun _ _ => (ratio_eq_iff hL b _ _).mpr)
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      refine Quot.inductionOn x fun φ => Quot.inductionOn y fun ψ => ?_
      exact fun h => Quot.sound ((ratio_eq_iff hL b φ ψ).mp h)
    · intro ξ
      obtain ⟨c, rfl⟩ := hL.1 ξ
      refine ⟨Quot.mk _ (twist b c), congrArg L ?_⟩
      apply Subtype.ext
      apply ContinuousMap.ext
      intro w
      exact mul_div_cancel_left (b.val w).left (c.val w)
  exact ⟨Equiv.ofBijective g hg, fun _ => rfl⟩

variable {G : Type z} [Group G] [TopologicalSpace G]
  {i : rootsOfUnity 2 ℂ →* G} {π : G →* S}

/-- A base genuine character identifies all genuine characters with ordinary ones. -/
theorem characterEquiv (hp : TopologicalGroup.IsSES i π) (θ₀ : GenuineCharacter i) :
    ∃ e : (S →ₜ* ℂˣ) ≃ GenuineCharacter i, ∀ ξ y, (e ξ).val y = θ₀.val y * ξ (π y) := by
  have hk : π.ker = i.range := MonoidHom.mulExact_iff.mp hp.mulExact
  let p : G →ₜ* S := ⟨π, hp.isOpenQuotientMap.continuous⟩
  let f (ξ : S →ₜ* ℂˣ) : GenuineCharacter i := ⟨θ₀.val * (ξ.comp p), by
    intro a
    have ha : π (i a) = 1 := show i a ∈ π.ker by rw [hk]; exact ⟨a, rfl⟩
    change θ₀.val (i a) * ξ (π (i a)) = _
    rw [θ₀.property, ha, map_one, mul_one]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ξ ξ' h
      apply ContinuousMonoidHom.ext
      intro x
      obtain ⟨y, rfl⟩ := hp.isOpenQuotientMap.surjective x
      exact mul_left_cancel (a := θ₀.val y) (DFunLike.congr_fun (congrArg Subtype.val h) y)
    · intro θ
      let c := θ.val / θ₀.val
      have hker : π.ker ≤ c.toMonoidHom.ker := by
        rw [hk]
        rintro _ ⟨a, rfl⟩
        exact div_eq_one.mpr ((θ.property a).trans (θ₀.property a).symm)
      let g := π.liftOfSurjective hp.isOpenQuotientMap.surjective ⟨c.toMonoidHom, hker⟩
      have he (y : G) : g (π y) = c y := by simp [g]
      have hg : Continuous g := hp.isOpenQuotientMap.isQuotientMap.continuous_iff.mpr (by
        rw [show g ∘ π = c from funext he]
        exact c.continuous)
      refine ⟨⟨g, hg⟩, Subtype.ext (ContinuousMonoidHom.ext fun y => ?_)⟩
      change θ₀.val y * g (π y) = θ.val y
      rw [he]
      exact mul_div_cancel _ _
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

/-- The graph of the equivalence attached to two base points. -/
def Graph (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (π : G →* S) (θ₀ : GenuineCharacter i)
    (b : ParameterLift t q) (E : GenuineCharacter i ≃ ParameterClasses t q) : Prop :=
  ∀ θ φ, E θ = Quot.mk _ φ ↔ ∀ y, θ.val y = θ₀.val y * L (ratio b φ) (π y)

theorem exists_graph (hp : TopologicalGroup.IsSES i π) (hL : IsOrdinaryTorusLLC ρ q L)
    (θ₀ : GenuineCharacter i) (b : ParameterLift t q) :
    ∃ E, Graph L π θ₀ b E := by
  obtain ⟨e, he⟩ := characterEquiv hp θ₀
  obtain ⟨f, hf⟩ := classEquiv hL b
  refine ⟨(f.trans e).symm, fun θ φ => ?_⟩
  rw [Equiv.symm_apply_eq, Equiv.trans_apply, hf]
  exact ⟨fun h y => h.symm ▸ he _ y, fun h => Subtype.ext
    (ContinuousMonoidHom.ext fun y => (h y).trans (he _ y).symm)⟩

variable {θ₀ : GenuineCharacter i} {b : ParameterLift t q}
    {E : GenuineCharacter i ≃ ParameterClasses t q}

theorem Graph.twist_eq (h : Graph L π θ₀ b E) (θ : GenuineCharacter i)
    (φ : ParameterLift t q) (he : E θ = Quot.mk _ φ) (z : ordinaryCocycles ρ q) :
    ∃ (θ' : GenuineCharacter i) (ψ : ParameterLift t q),
      (∀ y, θ'.val y = θ.val y * L z (π y)) ∧
      (∀ w, (ψ.val w).left = (φ.val w).left * z.val w) ∧ E θ' = Quot.mk _ ψ := by
  let ψ := twist φ z
  let θ' := E.symm (Quot.mk _ ψ)
  have h' : E θ' = Quot.mk _ ψ := E.apply_symm_apply _
  refine ⟨θ', ψ, fun y => ?_, fun _ => rfl, h'⟩
  rw [(h _ _).mp h' y, (h _ _).mp he y, ratio_twist, map_mul, ContinuousMonoidHom.mul_apply,
    mul_assoc]

theorem Graph.product (h : Graph L π θ₀ b E) (z₀ : ordinaryCocycles ρ q)
    (hz : ∀ w, z₀.val w = (b.val w).left * (b.val w).left)
    (hθ : ∀ y, L z₀ (π y) = θ₀.val y * θ₀.val y)
    (θ θ' : GenuineCharacter i) (φ ψ : ParameterLift t q)
    (he : E θ = Quot.mk _ φ) (he' : E θ' = Quot.mk _ ψ) :
    ∃ z : ordinaryCocycles ρ q,
      (∀ w, z.val w = (φ.val w).left * (ψ.val w).left) ∧
      ∀ y, L z (π y) = θ.val y * θ'.val y := by
  refine ⟨z₀ * (ratio b φ * ratio b ψ), fun w => ?_, fun y => ?_⟩
  · change z₀.val w * ((ratio b φ).val w * (ratio b ψ).val w) = _
    rw [hz, ratio_apply, ratio_apply, mul_mul_mul_comm, mul_div_cancel, mul_div_cancel]
  · rw [map_mul, map_mul, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply,
      (h _ _).mp he y, (h _ _).mp he' y, hθ, mul_mul_mul_comm]

/-- The parameter of one genuine character and ordinary equivariance determine the map. -/
theorem unique_of_twist (hp : TopologicalGroup.IsSES i π) (hL : IsOrdinaryTorusLLC ρ q L)
    (θ₀ : GenuineCharacter i) (b : ParameterLift t q)
    (E E' : GenuineCharacter i ≃ ParameterClasses t q)
    (h : E θ₀ = Quot.mk _ b) (h' : E' θ₀ = Quot.mk _ b)
    (he : ∀ θ φ, E θ = Quot.mk _ φ → ∀ z : ordinaryCocycles ρ q,
      ∃ (θ' : GenuineCharacter i) (ψ : ParameterLift t q),
        (∀ y, θ'.val y = θ.val y * L z (π y)) ∧
        (∀ w, (ψ.val w).left = (φ.val w).left * z.val w) ∧ E θ' = Quot.mk _ ψ)
    (he' : ∀ θ φ, E' θ = Quot.mk _ φ → ∀ z : ordinaryCocycles ρ q,
      ∃ (θ' : GenuineCharacter i) (ψ : ParameterLift t q),
        (∀ y, θ'.val y = θ.val y * L z (π y)) ∧
        (∀ w, (ψ.val w).left = (φ.val w).left * z.val w) ∧ E' θ' = Quot.mk _ ψ) : E = E' := by
  obtain ⟨e, hf⟩ := characterEquiv hp θ₀
  apply Equiv.ext
  intro θ
  obtain ⟨ξ, rfl⟩ := e.surjective θ
  obtain ⟨z, rfl⟩ := hL.1 ξ
  obtain ⟨θ, φ, hθ, hφ, heq⟩ := he _ _ h z
  obtain ⟨θ', φ', hθ', hφ', heq'⟩ := he' _ _ h' z
  have eh : θ = e (L z) := Subtype.ext (ContinuousMonoidHom.ext
    fun y => (hθ y).trans (hf _ y).symm)
  have eh' : θ' = e (L z) := Subtype.ext (ContinuousMonoidHom.ext
    fun y => (hθ' y).trans (hf _ y).symm)
  have hh : φ = φ' := ext fun w => (hφ w).trans (hφ' w).symm
  rw [← eh, heq, eh, ← eh', heq', hh]

end ParameterTorsor
end Langlands.Endoscopy.Cover
