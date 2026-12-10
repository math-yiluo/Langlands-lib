import Langlands.RingTheory.TwistedTraceIdempotentStatement
import Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily

/-!
# Proof: the twisted trace on the left ideal of an idempotent

`Langlands.twistedTraceIdempotent` proves `Langlands.TwistedTraceIdempotentStatement`.
-/

namespace Langlands

universe u

variable {B : Type u} [Ring B] {p : B}

/-- In the left ideal `B p` of an idempotent `p`, `p • p = p`. -/
theorem idempotent_smul_self_span (hp : IsIdempotentElem p) :
    p • (⟨p, Submodule.mem_span_singleton_self p⟩ : Submodule.span B {p}) =
      ⟨p, Submodule.mem_span_singleton_self p⟩ :=
  Subtype.ext hp.eq

/-- In the left ideal `B p` of an idempotent `p`, every `w` is `w • p`. -/
theorem eq_smul_idempotent_span (hp : IsIdempotentElem p) (w : Submodule.span B {p}) :
    (w : B) • (⟨p, Submodule.mem_span_singleton_self p⟩ : Submodule.span B {p}) = w :=
  Subtype.ext (mul_eq_self_of_mem_span_singleton hp w.2)

/-- Clause 1: for `x ∈ θ(p) B p`, the map `y ↦ θ(y) * x` is a `θ`-semilinear endomorphism of
`B p` sending `b * p` to `θ(b) * x`. -/
theorem exists_semilinear_span_idempotent (θ : B →+* B) (hp : IsIdempotentElem p) (x : B)
    (hx : ∃ c : B, x = θ p * c * p) :
    ∃ φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p}, ∀ b : B,
      (φ ⟨b * p, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self p)⟩ : B) =
        θ b * x := by
  obtain ⟨c, rfl⟩ := hx
  have hθx : θ p * (θ p * c * p) = θ p * c * p := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hp.eq]
  let φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p} :=
    { toFun := fun y => ⟨θ y * (θ p * c * p), Submodule.mem_span_singleton.mpr
          ⟨θ y * θ p * c, by simp only [smul_eq_mul, mul_assoc]⟩⟩
      map_add' := fun y₁ y₂ => Subtype.ext (by simp only [Submodule.coe_add, map_add, add_mul])
      map_smul' := fun a y => Subtype.ext (by
        simp only [Submodule.coe_smul, smul_eq_mul, map_mul, mul_assoc]) }
  refine ⟨φ, fun b => ?_⟩
  change θ (b * p) * (θ p * c * p) = θ b * (θ p * c * p)
  rw [map_mul, mul_assoc, hθx]

/-- Clause 2: every `θ`-semilinear endomorphism `φ` of `B p` satisfies `φ(p) ∈ θ(p) B p` and
`φ(b * p) = θ(b) * φ(p)`. -/
theorem semilinear_span_idempotent (θ : B →+* B) (hp : IsIdempotentElem p)
    (φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p}) :
    (∃ c : B, (φ ⟨p, Submodule.mem_span_singleton_self p⟩ : B) = θ p * c * p) ∧
      ∀ b : B,
        (φ ⟨b * p, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self p)⟩ : B) =
          θ b * (φ ⟨p, Submodule.mem_span_singleton_self p⟩ : B) := by
  set p₀ : Submodule.span B {p} := ⟨p, Submodule.mem_span_singleton_self p⟩
  have hp₀ : p • p₀ = p₀ := idempotent_smul_self_span hp
  have hφp : (φ p₀ : B) = θ p * (φ p₀ : B) := by
    conv_lhs => rw [← hp₀]
    rw [LinearMap.map_smulₛₗ]
    rfl
  refine ⟨?_, fun b => ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (φ p₀).2
    refine ⟨a, ?_⟩
    rw [hφp, ← ha, smul_eq_mul, mul_assoc]
  · have : (⟨b * p, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self p)⟩ :
        Submodule.span B {p}) = b • p₀ := rfl
    rw [this, LinearMap.map_smulₛₗ]
    rfl

/-- Clause 3: the twisted trace of a `θ`-semilinear endomorphism `φ` of `B p` is the class of
`φ(p)`, computed with the dual family made of `p` and the inclusion `B p → B`. -/
theorem twistedTrace_span_idempotent (θ : B →+* B) (hp : IsIdempotentElem p)
    (φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p}) :
    haveI := projective_span_singleton_of_isIdempotentElem hp
    twistedTrace φ =
      TwistedCocentre.mk θ (φ ⟨p, Submodule.mem_span_singleton_self p⟩ : B) := by
  have := projective_span_singleton_of_isIdempotentElem hp
  rw [← twistedTraceOfFamily_eq_twistedTrace (span_singleton_dualFamily hp) φ]
  simp [twistedTraceOfFamily]

/-- Clause 4: for idempotents `p`, `q`, the `B`-linear maps `B p → B q` are the right
multiplications by the elements of `p B q`. -/
theorem linearMap_span_idempotent {q : B} (hp : IsIdempotentElem p) :
    (∀ y : B, (∃ c : B, y = p * c * q) →
      ∃ f : Submodule.span B {p} →ₗ[B] Submodule.span B {q},
        ∀ w : Submodule.span B {p}, (f w : B) = (w : B) * y) ∧
    (∀ f : Submodule.span B {p} →ₗ[B] Submodule.span B {q},
      (∃ c : B, (f ⟨p, Submodule.mem_span_singleton_self p⟩ : B) = p * c * q) ∧
      ∀ w : Submodule.span B {p},
        (f w : B) = (w : B) * (f ⟨p, Submodule.mem_span_singleton_self p⟩ : B)) := by
  refine ⟨fun y hy => ?_, fun f => ?_⟩
  · obtain ⟨c, rfl⟩ := hy
    refine ⟨{ toFun := fun w => ⟨(w : B) * (p * c * q), Submodule.mem_span_singleton.mpr
                ⟨(w : B) * p * c, by simp only [smul_eq_mul, mul_assoc]⟩⟩
              map_add' := fun w₁ w₂ => Subtype.ext (by simp only [Submodule.coe_add, add_mul])
              map_smul' := fun a w => Subtype.ext (by
                simp only [Submodule.coe_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]) },
      fun w => rfl⟩
  · set p₀ : Submodule.span B {p} := ⟨p, Submodule.mem_span_singleton_self p⟩
    have hp₀ : p • p₀ = p₀ := idempotent_smul_self_span hp
    have hfp : (f p₀ : B) = p * (f p₀ : B) := by
      conv_lhs => rw [← hp₀]
      rw [map_smul]
      rfl
    refine ⟨?_, fun w => ?_⟩
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (f p₀).2
      refine ⟨a, ?_⟩
      rw [hfp, ← ha, smul_eq_mul, mul_assoc]
    · conv_lhs => rw [← eq_smul_idempotent_span hp w]
      rw [map_smul]
      rfl

/-- The twisted trace on the left ideals of idempotents. -/
theorem twistedTraceIdempotent : TwistedTraceIdempotentStatement.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ θ p hp x hx
    exact exists_semilinear_span_idempotent θ hp x hx
  · intro B _ θ p hp φ
    exact semilinear_span_idempotent θ hp φ
  · intro B _ θ p hp φ
    exact twistedTrace_span_idempotent θ hp φ
  · intro B _ p q hp _
    exact linearMap_span_idempotent hp

end Langlands
