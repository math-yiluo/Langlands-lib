import Langlands.Stabilization.Local.ArchimedeanWeil

/-! # Retractions of relative Weil extensions -/

noncomputable section
namespace Langlands.Stabilization.Local.ArchimedeanWeil

open NumberField ClassFieldTheory.Global WeilLocalization Topology
open scoped NumberField
open Langlands.Global.AdelicFunctoriality

universe u v w

private theorem glue {W Γ C L : Type*} [Group W] [Group Γ] [Group C] [Group L]
    [TopologicalSpace W] [IsTopologicalGroup W] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace C] [TopologicalSpace L] [IsTopologicalGroup L]
    (i : C →* W) (q : W →* Γ) (j : L →ₜ* W) (r : C →ₜ* L)
    (hi : IsOpenEmbedding i) (hq : Continuous q) (ex : i.range = q.ker)
    (surj : Function.Surjective (q.comp j.toMonoidHom))
    (ker : ∀ a, q (j (r a)) = 1) (inv : ∀ a b, i a = j b → r a = b)
    (act : ∀ b a, ∃ d, j b * i a * (j b)⁻¹ = i d ∧ b * r a * b⁻¹ = r d) :
    ∃ f : W →ₜ* L, (∀ b, f (j b) = b) ∧ ∀ g, q (j (f g)) = q g := by
  obtain ⟨s, hs⟩ := surj.hasRightInverse
  let l : W → L := s ∘ q
  have cl : Continuous l := (continuous_of_discreteTopology (f := s)).comp hq
  have ql (g : W) : q (j (l g)) = q g := hs _
  have lift (g : W) : ∃ a, i a = g * (j (l g))⁻¹ := by
    change g * (j (l g))⁻¹ ∈ i.range
    rw [ex, MonoidHom.mem_ker, map_mul, map_inv, ql, mul_inv_cancel]
  choose k hk using lift
  have ck : Continuous k := by
    apply hi.isInducing.continuous_iff.mpr
    rw [show i ∘ k = fun g => g * (j (l g))⁻¹ from funext hk]
    exact continuous_id.mul (j.continuous.comp cl).inv
  have dec (g : W) : i (k g) * j (l g) = g := by rw [hk, inv_mul_cancel_right]
  let f : W → L := fun g => r (k g) * l g
  have formula (a : C) (b : L) : f (i a * j b) = r a * b := by
    let g := i a * j b
    have h : i (a⁻¹ * k g) = j (b * (l g)⁻¹) := by
      rw [map_mul, map_inv, hk, map_mul, map_inv]
      change (i a)⁻¹ * (i a * j b * (j (l g))⁻¹) = _
      rw [mul_assoc, inv_mul_cancel_left]
    have he := inv _ _ h
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at he
    change r (k g) * l g = _
    rw [he, mul_assoc, inv_mul_cancel_right]
  have left (b : L) : f (j b) = b := by simpa using formula 1 b
  have mul (a d : C) (b e : L) :
      f (i a * j b * (i d * j e)) = f (i a * j b) * f (i d * j e) := by
    obtain ⟨z, hz, hr⟩ := act b d
    have h : i a * j b * (i d * j e) = i (a * z) * j (b * e) := by
      rw [map_mul, map_mul, ← hz]
      group
    rw [h, formula, formula, formula, map_mul, ← hr]
    group
  let ρ : W →ₜ* L := {
    toFun := f
    map_one' := by simpa using left 1
    map_mul' := fun g h => by simpa only [dec] using mul (k g) (k h) (l g) (l h)
    continuous_toFun := (r.continuous.comp ck).mul cl }
  refine ⟨ρ, left, fun g => ?_⟩
  change q (j (r (k g) * l g)) = q g
  rw [map_mul, map_mul, ker, one_mul, ql]

section Relative

variable {c : FundamentalClass.ClassFamily.{u}} {F E : Type u}
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]

open RelativeWeilGroup in
theorem relative {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (j : L →ₜ* RelativeWeilGroup c F E) (r : IdeleClassGroup (𝓞 E) E →ₜ* L)
    (surj : Function.Surjective ((RelativeWeilGroup.projection c F E).comp j.toMonoidHom))
    (ker : ∀ a, RelativeWeilGroup.projection c F E (j (r a)) = 1)
    (inv : ∀ a b, inclusion c F E a = j b → r a = b)
    (act : ∀ b a, b * r a * b⁻¹ =
      r (ideleClassEquiv (RelativeWeilGroup.projection c F E (j b)).toRingEquiv a)) :
    ∃ f : RelativeWeilGroup c F E →ₜ* L, (∀ b, f (j b) = b) ∧
      ∀ g, RelativeWeilGroup.projection c F E (j (f g)) = RelativeWeilGroup.projection c F E g := by
  revert j
  rw [show krullTopology F E = relativeGaloisTopology F E from DiscreteTopology.eq_bot]
  let := relativeGaloisTopology F E
  intro j surj ker inv act
  exact glue (inclusion c F E) (RelativeWeilGroup.projection c F E) j r
    (isOpenEmbedding_inclusion c F E) (continuousProjection c F E).continuous
    (RelativeWeilGroup.exact c F E) surj ker inv
    (fun b a => ⟨_, conjugation c F E (j b) a, act b a⟩)

end Relative

/-- A retraction after conjugation at one level gives an absolute retraction
and lifts the cocycle representatives without changing their second term. -/
theorem absolute {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    {L : Type} [Group L] [TopologicalSpace L] (j : L →ₜ* S.WeilGroup)
    (x : RelativeWeilGroup c F E)
    (lift : ∃ f : RelativeWeilGroup c F E →ₜ* L,
      (∀ b, f (S.conjLevelMap E x j b) = b) ∧ ∀ g,
        RelativeWeilGroup.projection c F E (S.conjLevelMap E x j (f g)) =
          RelativeWeilGroup.projection c F E g) : Splits.{u,v,w} S E j := by
  obtain ⟨f, left, hf⟩ := lift
  let m := S.conjLevelMap E x (ContinuousMonoidHom.id S.WeilGroup)
  let r := f.comp m
  have hr (b : L) : r (j b) = b := left b
  have hq (g : S.WeilGroup) : projection S E (j (r g)) = projection S E g := by
    let q := RelativeWeilGroup.projection c F E
    have e : q (x * S.toLevel E (j (r g)) * x⁻¹) = q (x * S.toLevel E g * x⁻¹) := hf (m g)
    simp only [map_mul, mul_right_cancel_iff, mul_left_cancel_iff] at e
    exact e
  refine ⟨⟨r, hr, hq⟩, ?_⟩
  intro A _ _ B _ D z
  induction z using Quotient.inductionOn with
  | _ z =>
    let y : Cocycle D (projection S E) := {
      f := z.f ∘ r
      continuous := z.continuous.comp r.continuous
      law := fun g h => by
        change z.f (r (g * h)) = _
        rw [map_mul, z.law, show ((projection S E).comp j.toMonoidHom) (r g) =
          projection S E g from hq g]
        rfl
      b := z.b
      compat := fun g => by
        have e := z.compat (r g)
        change D.second (projection S E (j (r g))) z.b = _ at e
        rw [hq] at e
        exact e }
    have hy : y.pull j = z := by
      have e : (z.f ∘ r) ∘ j = z.f := funext fun b => congrArg z.f (hr b)
      unfold Cocycle.pull
      dsimp only [y]
      congr
    exact ⟨Quotient.mk _ y, congrArg (Quotient.mk _) hy⟩

end Langlands.Stabilization.Local.ArchimedeanWeil
