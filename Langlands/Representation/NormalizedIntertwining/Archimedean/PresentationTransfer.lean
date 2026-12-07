import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviQuotientKernel

/-!
# Transfer of presentations along Levi quotients

Let `Q` be a Levi quotient from singleton character blocks `π̃` onto blocks `π` of a shape `B`,
and suppose the Levi product transform `Q'` of the permuted data is a Levi quotient of the
permuted blocks. A presentation of the refined operator `M(σ̃, π̃, ·)` then induces a
presentation of `M(σ, π, ·)` with denominator `s ↦ den(s̃)`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}
  [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

namespace IsLeviQuotient

variable {B : BlockShape N} {π : Blocks F B} {πt : Blocks F (singletons N)}
  {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
  {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
  (hQ : IsLeviQuotient B π πt D c ν)
  (χt : ∀ p : Fin (singletons N).length,
    Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
  (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)

/-- `toLinearMap_shift` for parameters of the principal series given up to equality. -/
theorem toLinearMap_shift' (s t : Fin B.length → ℂ) (u v : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) (hv : v = singletonParameter B t)
    (f : inducedKFinite πt u) :
    hQ.toLinearMap t v hv (borelFlatWeight.shift χt hχt hχtmem u v f) =
      hQ.shift χt hχt hχtmem s t (hQ.toLinearMap s u hu f) := by
  subst hu hv
  exact hQ.toLinearMap_shift χt hχt hχtmem s t f

end IsLeviQuotient

variable [MeasurableSpace F] [BorelSpace F]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A presentation of the refined operator `M(σ̃, π̃, ·)` induces a presentation of `M(σ, π, ·)`
with denominator `s ↦ den(s̃)`, when `I(π, ·)` and `I(σπ, ·)` are Levi quotients of the
principal series for permuted data and the intertwining integrals of the Levi majorants
converge on a cone. -/
theorem exists_unnormalizedPresentation_of_leviQuotient (μ : AdditiveHaarMeasure F)
    (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) {π : Blocks F B}
    {πt : Blocks F (singletons N)} {r : Fin B.length → ℕ}
    {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
    {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
    (hQ : IsLeviQuotient B π πt D c ν)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
      (fun i => ν (σ⁻¹ i)))
    (χt : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)
    (χt' : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
    (hχt' : ∀ p (v : ((permutedBlocks (singletonPermutation B σ) πt :
      Blocks F (singletons N)) p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1)
    (hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) p).space)
    (P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt) id
      (permutedParameter (singletonPermutation B σ)))
    (hP : IsUnnormalizedPresentation μ (singletonPermutation B σ) πt P)
    (hmaj : ∀ L : ℕ, ∃ c₁ : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c₁ < (s ij.1).re - (s ij.2).re) →
      ∀ {f : Langlands.GeneralLinear N F → ℂ}, f ∈ inducedKFinite πt (singletonParameter B s) →
      ∀ D' : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ D', X ∈ compactLeviDirections B) →
      D'.length ≤ L → ∀ g : Langlands.GeneralLinear N F,
        Integrable (fun x : InversionCoordinates B σ → F =>
            leviSupMajorant F B D' f
              ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure)) :
    ∃ P' : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation μ σ π P' ∧
        P'.den = fun s => P.den (singletonParameter B s) := by
  classical
  have hsp : Differentiable ℂ (singletonParameter B) := by
    change Differentiable ℂ fun t : Fin B.length → ℂ => fun p => t (B.coordinateBlock p)
    exact differentiable_pi.mpr fun p => differentiable_apply _
  -- The transferred numerator `A(s) = Q' ∘ num(s̃)` on the principal series.
  let A : ∀ s : Fin B.length → ℂ,
      inducedKFinite πt (singletonParameter B s) →ₗ[ℂ]
        inducedKFinite (permutedBlocks σ π) (permutedParameter σ s) :=
    fun s => hQ'.toLinearMap (permutedParameter σ s) _
      (permutedParameter_singletonParameter B σ s) ∘ₗ (P.num (singletonParameter B s)).1
  have hker : ∀ s f, hQ.toLinearMap s (singletonParameter B s) rfl f = 0 → A s f = 0 := by
    intro s f hf
    apply Subtype.ext
    exact leviQuotient_kernel μ B σ hQ χt hχt hχtmem χt' hχt' hχt'mem P hP hmaj s f
      (congrArg Subtype.val hf)
  -- `A(s)` factors through the quotient map.
  choose S hS using fun s => (hQ.toLinearMap s (singletonParameter B s) rfl).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hQ.toLinearMap_surjective s _ rfl))
  let numLin : ∀ s : Fin B.length → ℂ,
      inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π) (permutedParameter σ s) :=
    fun s => A s ∘ₗ S s
  have hnumQ : ∀ s f, numLin s (hQ.toLinearMap s (singletonParameter B s) rfl f) = A s f := by
    intro s f
    have h0 : hQ.toLinearMap s (singletonParameter B s) rfl
        (S s (hQ.toLinearMap s (singletonParameter B s) rfl f) - f) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hS s, LinearMap.id_apply, sub_self]
    have h1 := hker s _ h0
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  -- `(𝔤, K)`-equivariance.
  have hPK : ∀ t k (f : inducedKFinite πt t), (P.num t).1 (inducedRep πt t k f) =
      inducedRep _ (permutedParameter (singletonPermutation B σ) t) k ((P.num t).1 f) :=
    fun t => (HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).2).1
  have hPL : ∀ t (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite πt t),
      (P.num t).1 (inducedLie πt t (1 ⊗ₜ X) f) =
      inducedLie _ (permutedParameter (singletonPermutation B σ) t) (1 ⊗ₜ X)
        ((P.num t).1 f) :=
    fun t X => (HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).2).2 (1 ⊗ₜ X)
  have hnumK : ∀ s k v, numLin s (inducedRep π s k v) =
      inducedRep (permutedBlocks σ π) (permutedParameter σ s) k (numLin s v) := by
    intro s k v
    obtain ⟨f, rfl⟩ := hQ.toLinearMap_surjective s _ rfl v
    rw [← hQ.toLinearMap_inducedRep, hnumQ s, hnumQ s]
    exact (congrArg (hQ'.toLinearMap _ _ (permutedParameter_singletonParameter B σ s))
      (hPK _ k f)).trans
      (hQ'.toLinearMap_inducedRep _ _ (permutedParameter_singletonParameter B σ s) k _)
  have hnumL : ∀ s (X : Matrix (Fin N) (Fin N) F) v, numLin s (inducedLie π s (1 ⊗ₜ X) v) =
      inducedLie (permutedBlocks σ π) (permutedParameter σ s) (1 ⊗ₜ X) (numLin s v) := by
    intro s X v
    obtain ⟨f, rfl⟩ := hQ.toLinearMap_surjective s _ rfl v
    rw [← hQ.toLinearMap_inducedLie, hnumQ s, hnumQ s]
    exact (congrArg (hQ'.toLinearMap _ _ (permutedParameter_singletonParameter B σ s))
      (hPL _ X f)).trans
      (hQ'.toLinearMap_inducedLie _ _ (permutedParameter_singletonParameter B σ s) X _)
  -- The denominator.
  have hden : ∃ t, P.den (singletonParameter B t) ≠ 0 := by
    obtain ⟨c₂, hc₂⟩ := id hP
    obtain ⟨t, ht⟩ := inversionCone_nonempty σ c₂
    exact ⟨t, (hc₂ _ (singletonParameter_cone B σ ht)).1⟩
  -- The chart numerator.
  obtain ⟨Lft, hLft⟩ := (compactRestriction (π := π) (s := 0)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective _))
  have hchart : ∀ t (f : inducedKFinite π t), compactRestriction (numLin t f) =
      compactRestriction (numLin t (hQ.shift χt hχt hχtmem 0 t (Lft (compactRestriction f)))) := by
    intro t f
    have hL : Lft (compactRestriction f) = hQ.shift χt hχt hχtmem t 0 f := by
      rw [← hQ.compactRestriction_shift χt hχt hχtmem t 0 f]
      exact LinearMap.congr_fun hLft _
    rw [hL, hQ.shift_shift, hQ.shift_self]
  have h0 : (0 : Fin (singletons N).length → ℂ) =
      singletonParameter (permutedShape B σ) (permutedParameter σ 0) := rfl
  have hdiff : ∀ (φ : CompactChart F B) (k : unitaryCompact F N) (m : (permutedShape B σ).Levi F),
      Differentiable ℂ fun t =>
        compactRestriction (numLin t (hQ.shift χt hχt hχtmem 0 t (Lft φ))) k m := by
    intro φ k m
    obtain ⟨f₀, hf₀⟩ := hQ.toLinearMap_surjective 0 (singletonParameter B 0) rfl (Lft φ)
    let Λ : inducedKFinite (permutedBlocks (singletonPermutation B σ) πt :
        Blocks F (singletons N)) 0 →ₗ[ℂ] ℂ :=
      { toFun := fun G => compactRestriction (hQ'.toLinearMap (permutedParameter σ 0) 0 h0 G) k m
        map_add' := fun G₁ G₂ => by rw [map_add, map_add]; rfl
        map_smul' := fun a G => by rw [map_smul, map_smul]; rfl }
    have hEq : ∀ t, compactRestriction (numLin t (hQ.shift χt hχt hχtmem 0 t (Lft φ))) k m =
        Λ (landing χt hχt hχtmem χt' hχt' hχt'mem P (singletonParameter B 0)
          (singletonParameter B t) f₀) := by
      intro t
      have h1 := hQ.toLinearMap_shift χt hχt hχtmem 0 t f₀
      rw [hf₀] at h1
      rw [← h1, hnumQ]
      have h2 := hQ'.toLinearMap_shift' χt' hχt' hχt'mem (permutedParameter σ t)
        (permutedParameter σ 0) _ 0 (permutedParameter_singletonParameter B σ t) h0
        ((P.num (singletonParameter B t)).1
          (borelFlatWeight.shift χt hχt hχtmem (singletonParameter B 0)
            (singletonParameter B t) f₀))
      have h3 := congrArg (fun G => compactRestriction G k m) h2
      refine Eq.trans ?_ h3.symm
      simp only
      rw [hQ'.compactRestriction_shift]
      rfl
    rw [show (fun t => compactRestriction (numLin t (hQ.shift χt hχt hχtmem 0 t (Lft φ))) k m) =
      fun t => Λ (landing χt hχt hχtmem χt' hχt' hχt'mem P (singletonParameter B 0)
        (singletonParameter B t) f₀) from funext hEq]
    exact (differentiable_landing χt hχt hχtmem χt' hχt' hχt'mem P (singletonParameter B 0) Λ
      f₀).comp hsp
  let P' : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { den := fun s => P.den (singletonParameter B s)
      den_differentiable := P.den_differentiable.comp hsp
      den_ne_zero := hden
      chartNumerator := fun t =>
        compactRestriction ∘ₗ numLin t ∘ₗ hQ.shift χt hχt hχtmem 0 t ∘ₗ Lft
      chartNumerator_differentiable := hdiff
      num := fun s => ⟨numLin s, mem_coefficientIntertwiners_of_real (numLin s) (hnumK s)
        (hnumL s)⟩
      chart := hchart }
  refine ⟨P', ?_, rfl⟩
  -- The value on the cone is the intertwining integral.
  let L := Finset.univ.sup fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length
  have hL : ∀ j : (∀ i, Fin (r i)), (leviWord B fun i => D i (j i)).length ≤ L :=
    fun j => Finset.le_sup (f := fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length)
      (Finset.mem_univ j)
  obtain ⟨c₁, hc₁⟩ := hmaj L
  obtain ⟨c₂, hc₂⟩ := id hP
  refine ⟨max c₁ c₂, fun s hs => ?_⟩
  have ht₂ := singletonParameter_cone B σ (c := c₂)
    fun ij hij => (le_max_right _ _).trans_lt (hs ij hij)
  obtain ⟨hreg, hint⟩ := hc₂ _ ht₂
  refine ⟨hreg, fun f g => ?_⟩
  obtain ⟨f', rfl⟩ := hQ.toLinearMap_surjective s _ rfl f
  have hsm := smooth_of_mem_inducedKFinite f'
  have hT : (fun h => ∫ x, (f' : Langlands.GeneralLinear N F → ℂ)
      ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
        ∂(Measure.pi fun _ => μ.measure)) =
      ((P.value (singletonParameter B s)).1 f' : Langlands.GeneralLinear N F → ℂ) := by
    funext h
    calc _ = ∫ y, (f' : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F (singletons N) (singletonPermutation B σ))⁻¹ *
            inversionRadical F (singletons N) (singletonPermutation B σ) y * h)
            ∂(Measure.pi fun _ => μ.measure) := by
          rw [weylRepresentative_singletonPermutation B σ F]
          exact (integral_inversionRadical_singletonPermutation B σ F μ.measure
            (fun y => (f' : Langlands.GeneralLinear N F → ℂ)
              ((weylRepresentative F B σ)⁻¹ * y * h))).symm
      _ = _ := (hint f' h).2
  have hTsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun h => ∫ x,
      (f' : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
        ∂(Measure.pi fun _ => μ.measure)) := by
    rw [hT]
    exact smooth_of_mem_inducedKFinite _
  have hint' : ∀ D' : List (Matrix (Fin N) (Fin N) F),
      (∀ X ∈ D', X ∈ compactLeviDirections B) → D'.length ≤ L → ∀ g,
        Integrable (fun x => leviSupMajorant F B D' f'
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure) := by
    intro D' hD hDL g
    refine hc₁ s (fun ij hij => ?_) f'.2 D' hD hDL g
    have := hs ij hij
    rw [Complex.sub_re] at this
    exact (le_max_left _ _).trans_lt this
  have hex := leviDistributionTransform_intertwining μ.measure B σ D c ν hQ.finite hQ.skew
    hsm hTsm hL hint' g
  refine ⟨hex.1, hex.2.trans ?_⟩
  have hv : (((P'.value s).1 (hQ.toLinearMap s (singletonParameter B s) rfl f') :
      inducedKFinite (permutedBlocks σ π) (permutedParameter σ s)) :
        Langlands.GeneralLinear N F → ℂ) =
      (P.den (singletonParameter B s))⁻¹ •
        leviDistributionTransform (permutedShape B σ) (r := fun i => r (σ⁻¹ i))
          (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
          ((P.num (singletonParameter B s)).1 f' : Langlands.GeneralLinear N F → ℂ) := by
    change (P.den (singletonParameter B s))⁻¹ •
      ((numLin s (hQ.toLinearMap s (singletonParameter B s) rfl f') :
        inducedKFinite (permutedBlocks σ π) (permutedParameter σ s)) :
          Langlands.GeneralLinear N F → ℂ) = _
    rw [hnumQ]
    rfl
  have hval : ((P.value (singletonParameter B s)).1 f' : Langlands.GeneralLinear N F → ℂ) =
      (P.den (singletonParameter B s))⁻¹ •
        ((P.num (singletonParameter B s)).1 f' : Langlands.GeneralLinear N F → ℂ) := rfl
  rw [hT, hval, leviDistributionTransform_smul _ _ _ _ _ (smooth_of_mem_inducedKFinite _)]
  exact (congrFun hv g).symm

end Langlands.NormalizedIntertwining.Archimedean
