import Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm
import Langlands.Correspondence.Laumon.ConstantGraphLocalTerm

/-!
# Reduction of the one-point local term of a curve automorphism to proportionality

`CurveEndomorphismGraphPointLocalTermProportionalStatement` gives, for each point `x` of the
curve, a constant `c` with `LT_x(h) = length • c` for all endomorphisms `h ≠ 1`. Applied to the
constant endomorphism through the rational point at `x`, whose local term is `1` by
`ConstantGraph.localTerm_traceClass_unitGraph_const_eq_one` and whose fixed point has length
`1`, it forces `c = 1`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The local ring of the spectrum of a field at its point has length `1` over itself. -/
lemma length_stalk_spec_field (K : Type u) [Field K] (p : Spec (CommRingCat.of K)) :
    Module.length ((Spec (CommRingCat.of K)).presheaf.stalk p)
      ((Spec (CommRingCat.of K)).presheaf.stalk p) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_self_iff_isUnit]
  refine ⟨inferInstance, fun a ha ↦ ?_⟩
  by_contra hu
  have hm : a ∈ maximalIdeal ((Spec (CommRingCat.of K)).presheaf.stalk p) := hu
  rw [maximalIdeal_stalk_spec_field_eq_bot, Ideal.mem_bot] at hm
  exact ha hm

set_option synthInstance.maxHeartbeats 400000 in
/-- **Proportionality of local terms implies the one-point local term formula.** -/
theorem curveAutomorphismGraphPointLocalTermProportionalReduction :
    CurveAutomorphismGraphPointLocalTermProportionalReductionStatement.{u} := by
  intro hP ℓ _ k _ _ _ _ C _ _ _ σ hσ F B _ _ j _ _ b hb
  let y : C.left := F.ι.left (j.left b)
  obtain ⟨c, hc⟩ := hP ℓ k C y
  -- the image `y` of the one-point scheme `B` is a closed point of `C`
  have hy : IsClosed ({y} : Set C.left) := by
    let g : B.left ⟶ C.left := (j ≫ F.ι).left
    have : IsSeparated C.hom := inferInstance
    have hw : g ≫ C.hom = B.hom := Over.w (j ≫ F.ι)
    have : IsProper (g ≫ C.hom) := by rw [hw]; infer_instance
    have : IsProper g := IsProper.of_comp g C.hom
    have hrange : Set.range g.base = ({y} : Set C.left) := by
      ext z
      constructor
      · rintro ⟨b', rfl⟩
        rw [hb b']
        rfl
      · rintro rfl
        exact ⟨b, rfl⟩
    have := g.isClosedMap.isClosed_range
    rwa [hrange] at this
  -- the rational point at `y`
  let x₀ : RationalPoint C :=
    Over.homMk (pointOfClosedPoint C.hom y hy) (pointOfClosedPoint_comp C.hom y hy)
  have hx₀ (p : (point k).left) : x₀.left p = y := pointOfClosedPoint_apply C.hom y hy p
  -- the constant endomorphism through `y` is not the identity, as `C` has two points
  have hconst : ConstantGraph.const x₀ ≠ 𝟙 C := by
    intro heq
    have hall (z : C.left) : z = y := by
      have e : (ConstantGraph.const x₀).left z = z := by rw [heq]; rfl
      rw [← e]
      exact hx₀ _
    have hcoh := Scheme.coheight_eq_one_of_isClosed C.hom hy
    have h0 : Order.coheight y = 0 := Order.coheight_eq_zero.2 fun z _ ↦ by rw [hall z]
    rw [h0] at hcoh
    exact zero_ne_one hcoh
  -- the constant `c` is the local term of the constant endomorphism, which is `1`
  have : Subsingleton (point k).left := ⟨fun p q ↦ by
    have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
    have : q.asIdeal.IsPrime := PrimeSpectrum.isPrime q
    exact PrimeSpectrum.ext
      (by rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal])⟩
  -- the fixed locus of the constant endomorphism is `point k`, with `j₀` its identity
  let F₀ := ConstantGraph.constFixedLocus ℓ x₀
  let j₀ : point k ⟶ F₀.F := 𝟙 (point k)
  have : IsOpenImmersion j₀.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 (Spec (CommRingCat.of k))))
  have : IsClosedImmersion j₀.left :=
    inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
  have hB (a : F₀.F.left) : Set.range j₀.left.base = {a} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim (α := (point k).left) _ _, fun _ ↦ ⟨z, rfl⟩⟩
  have h1 := hc (ConstantGraph.const x₀) hconst F₀ (point k) j₀ (default : Spec (.of k))
    (fun _ ↦ Subsingleton.elim _ _) (hx₀ _)
  have h2 := ConstantGraph.localTerm_traceClass_unitGraph_const_eq_one x₀ F₀ j₀ (hB _)
  have hl : Module.length ((point k).left.presheaf.stalk (default : Spec (.of k)))
      ((point k).left.presheaf.stalk (default : Spec (.of k))) = 1 :=
    length_stalk_spec_field k _
  have hc1 : c = 1 := by
    rw [hl, ENat.toNat_one, one_smul] at h1
    exact h1.symm.trans h2
  rw [hc σ.hom hσ F B j b hb rfl, hc1, nsmul_one]

end Langlands.Henniart.Laumon
