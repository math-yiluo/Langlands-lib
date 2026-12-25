import Langlands.Endoscopy.Cover.RealKernel
import Langlands.Endoscopy.Cover.TorusProof

/-! # Evaluation at the nontrivial pair and finite-order characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Representation

universe u

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  (c : RealConjugation Γ) (ρ : Representation ℤ Γ M)

/-- On the class of `m`, `realValue` is the value of the cocycle at `(σ, σ)` on `m`. -/
lemma realValue_mk (t : TwoCocycle ρ) (m : M) :
    realValue c ρ t (.ofAdd (Coinvariants.mk ρ m)) =
      TwoCocycle.eval ρ t (c.σ, c.σ) (.ofAdd m) := rfl

/-- A normalized cocycle of the group of order two is determined by its value at `(σ, σ)`. -/
theorem realValue_injective : Function.Injective (realValue c ρ) := by
  intro t v h
  apply (TwoCocycle.rep ρ).injective
  apply Subtype.ext
  obtain ⟨_, tl, tr, _⟩ := ((TwoCocycle.rep ρ) t).property
  obtain ⟨_, vl, vr, _⟩ := ((TwoCocycle.rep ρ) v).property
  funext ⟨s,r⟩
  rcases c.cases s with rfl|rfl
  · rw [tl, vl]
  rcases c.cases r with rfl|rfl
  · rw [tr, vr]
  exact MonoidHom.ext fun x => DFunLike.congr_fun h (.ofAdd (Coinvariants.mk ρ x.toAdd))

variable [DiscreteTopology Γ]

/-- Every character of the coinvariants is the value at `(σ, σ)` of a normalized cocycle. -/
theorem realValue_surjective : Function.Surjective (realValue c ρ) := by
  classical
  intro a
  let b : DualPoints M := a.comp (Coinvariants.mk ρ).toAddMonoidHom.toMultiplicative
  let z : Γ × Γ → DualPoints M := fun p => if p.1 = 1 ∨ p.2 = 1 then 1 else b
  have hz : z ∈ cocycleSubgroup ρ := by
    refine ⟨IsLocallyConstant.of_discrete _, fun s => by simp [z], fun s => by simp [z], ?_⟩
    intro s r q m
    have hb : ∀ g, b (.ofAdd (ρ g m)) = b (.ofAdd m) := by
      intro g
      change a (.ofAdd (Coinvariants.mk ρ (ρ g m))) = a (.ofAdd (Coinvariants.mk ρ m))
      rw [Coinvariants.mk_self_apply]
    rcases c.cases s with rfl|rfl <;> rcases c.cases r with rfl|rfl <;>
      rcases c.cases q with rfl|rfl <;> simp [z, c.sq, c.ne, hb]
  refine ⟨(TwoCocycle.rep ρ).symm ⟨z,hz⟩, MonoidHom.ext fun x => ?_⟩
  obtain ⟨m,hm⟩ := Coinvariants.mk_surjective ρ x.toAdd
  rw [← (show Multiplicative.ofAdd (Coinvariants.mk ρ m) = x from congrArg Multiplicative.ofAdd hm)]
  change z (c.σ,c.σ) (.ofAdd m) = b (.ofAdd m)
  simp [z, c.ne]

/-- The unit-circle part of a point of the circle is the point itself. -/
lemma circlePart_toUnits (x : Circle) : circlePart (Circle.toUnits x) = x := by
  apply Circle.ext
  change (x : ℂ) / (‖(x : ℂ)‖ : ℂ) = (x : ℂ)
  simp

/-- The real kernel embeds in the Pontryagin dual of the discrete cocycles. -/
theorem realEmbedding_injective : Function.Injective (realEmbedding c ρ) := by
  let : TopologicalSpace (RealKernel ρ) := ⊥
  let : DiscreteTopology (RealKernel ρ) := ⟨rfl⟩
  intro x y h
  apply (evalDual_bijective (RealKernel ρ)).1
  apply PontryaginDual.ext
  intro χ
  obtain ⟨t, ht⟩ := realValue_surjective c ρ (Circle.toUnits.comp χ.toMonoidHom)
  have e : circlePart (realValue c ρ t x) = circlePart (realValue c ρ t y) :=
    DFunLike.congr_fun h t
  rw [ht] at e
  change circlePart (Circle.toUnits (χ x)) = circlePart (Circle.toUnits (χ y)) at e
  rw [circlePart_toUnits, circlePart_toUnits] at e
  exact e

variable {n : ℕ} [NeZero n]

omit [DiscreteTopology Γ] in
/-- The restriction of a finite-order character represented by `t` takes the values of
`realValue` at `t`. -/
theorem realRestriction_eq (χ : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (t : TwoCocycle ρ) (ht : Represents ρ χ t) (x : RealKernel ρ) :
    (realRestriction c ρ n χ x : ℂˣ) = realValue c ρ t x := by
  have hn : realValue c ρ t x ∈ rootsOfUnity n ℂ := by
    apply (mem_rootsOfUnity _ _).mpr
    rw [← MonoidHom.pow_apply, ← map_pow, represents_pow ρ χ t ht, map_one, MonoidHom.one_apply]
  have hnorm := Complex.norm_eq_one_of_mem_rootsOfUnity hn
  change (χ (realEmbedding c ρ x) : ℂˣ) = _
  rw [ht]
  apply Units.ext
  change (realValue c ρ t x : ℂ) / (‖(realValue c ρ t x : ℂ)‖ : ℂ) = _
  rw [hnorm, Complex.ofReal_one, div_one]

omit [DiscreteTopology Γ] in
private theorem realRestriction_injective : Function.Injective (realRestriction c ρ n) := by
  intro χ ψ h
  obtain ⟨t,ht,_⟩ := represents_unique ρ χ
  obtain ⟨s,hs,_⟩ := represents_unique ρ ψ
  have hts : t = s := by
    apply realValue_injective c ρ
    refine MonoidHom.ext fun x => ?_
    rw [← realRestriction_eq c ρ χ t ht, ← realRestriction_eq c ρ ψ s hs, h]
  subst s
  exact ContinuousMonoidHom.ext fun κ => Subtype.ext ((ht κ).trans (hs κ).symm)

private theorem realRestriction_surjective : Function.Surjective (realRestriction c ρ n) := by
  intro a
  obtain ⟨t, ht⟩ := realValue_surjective c ρ ((rootsOfUnity n ℂ).subtype.comp a)
  have hp : t ^ n = 1 := by
    apply realValue_injective c ρ
    rw [map_pow, ht, map_one]
    refine MonoidHom.ext fun x => ?_
    exact (mem_rootsOfUnity _ _).mp (a x).property
  let χ : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ :=
    { toFun κ := ⟨Circle.toUnits (κ t), (mem_rootsOfUnity _ _).mpr (by
        rw [← map_pow, ← map_pow, hp, map_one, map_one])⟩
      map_one' := Subtype.ext (map_one Circle.toUnits)
      map_mul' κ ξ := Subtype.ext (map_mul Circle.toUnits (κ t) (ξ t))
      continuous_toFun := by
        have hc : Continuous (fun κ : PontryaginDual (TwoCocycle ρ) => κ t) :=
          (evalDual _ t).continuous
        have hu : Continuous Circle.toUnits :=
          Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
        exact (hu.comp hc).subtype_mk _ }
  refine ⟨χ, MonoidHom.ext fun x => Subtype.ext ?_⟩
  rw [realRestriction_eq c ρ χ t (fun _ => rfl), ht]
  rfl

/-- Kaletha, Proposition 2.9.1 and Corollary 2.9.2: the real kernel embedding and the
comparison of finite-order characters. -/
theorem realKernel : RealKernelStatement.{u} := by
  intro Δ A _ _ _ _ d α
  exact ⟨⟨realValue_injective d α, realValue_surjective d α⟩, realEmbedding_injective d α,
    fun _ _ _ _ => PontryaginDual.ext fun _ => rfl,
    fun _ _ => ⟨⟨realRestriction_injective d α, realRestriction_surjective d α⟩,
      realRestriction_eq d α⟩⟩

end Langlands.Endoscopy.Cover
