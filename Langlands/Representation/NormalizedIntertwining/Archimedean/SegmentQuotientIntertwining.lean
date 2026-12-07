import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint

/-!
# The normalized operator of segment quotients as a restricted operator, at a point

Mœglin–Waldspurger (1989), §I.10, p. 639, for `F = ℝ` and `F = ℂ`: for blocks `J_i` realizing
`J(π_i, x_i, x_i + k_i)` with discrete series `π_i`, the normalized operator `N(τ, J, ·)` is
the operator `N_σ(·)` of the Lemma of MW §I.8, for the permutation `σ` of the segment factors
that moves segment `i` whole to the place `τ i`. The statement here is pointwise: holomorphy of
`N_σ` at `s` gives holomorphy of `N(τ, J, ·)` at `s`, and the two values there agree up to
maps of `(𝔤, K)`-modules. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW §I.10, p. 639, "`N(σ', J, ·)` n'est autre que l'opérateur `N_{σ'}(·)`", at a point,
in the notation used here: `N(τ, J, ·)` is the operator `N_σ(·)` of the Lemma of MW §I.8 for
the permutation `σ` moving whole segments attached to `τ`. This is stated for
the archimedean data `S` of `F` and the additive character `ψ_c` (`c ∈ Fˣ`). Let `π_i`
(`i < m`) be irreducible admissible discrete series blocks of `GL_{n_i + 1}(F)` (MW §I.3),
`x_i ∈ ℝ`, and `J_i` a block realizing `J(π_i, x_i, x_i + k_i)` (`IsSegmentQuotient`). Let
`τ ∈ S_m`, and let `σ` be the permutation of the `∑ (k_i + 1)` segment factors moving the
factors of segment `i` to the place `τ i`, in their order (`refinedPermutation` for the
refinement of block `i` into `k_i + 1` blocks of rank `n_i + 1`). With `w'`, `μ`, `λ'`, `λ`,
`w`, `ρ = w'π'` and the families `A₂ = N(w, w'π', w'λ'(t))` and `N(σ, ww'π', ww'λ'(t))` as in
`DiscreteSeriesSegmentDiagramFor`, let `E(t) : I(J, t) → I(ww'π', ww'λ'(t))` be injective maps
of `(𝔤, K)`-modules, given by one map on the compact charts, whose image is the image of `A₂`
wherever `A₂` has a value, and `N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)` the family presented
by the presentations `Q` with `den₆ • Q.num = Q.den • (num₆ ∘ E)` for a presentation
`(den₆, num₆)` of `N(σ, ww'π', ww'λ'(t))`. If `N_σ` is holomorphic at `s`, then `N(τ, J, ·)`
is holomorphic at `s`, and for any values `A = N(τ, J, s)` and `Aσ = N_σ(s)` there are a
bijective map of `(𝔤, K)`-modules `T₁ : I(J, s) → I(J, s)` and an injective map of
`(𝔤, K)`-modules `T₂ : I(τJ, τs) → I(σww'π', σww'λ'(s))` with `Aσ ∘ T₁ = T₂ ∘ A`. -/
def SegmentQuotientIntertwiningAtPointFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let σ : Equiv.Perm (Fin (∑ i, (k i + 1))) := refinedPermutation (segmentBlockShape n k)
      (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam
    ∀ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) →
      (∀ t, Function.Injective (E t).1) →
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1) →
      let HN : MeromorphicFamily (B := SJ) (B' := permutedShape S₃ σ) J
          (permutedBlocks (B := S₃) σ wρ) (fun t : Fin m → ℂ => (t : Fin SJ.length → ℂ))
          (fun t => permutedParameter (B := S₃) σ (wlam t)) → Prop :=
        fun Q => ∃ P₆, H₆ P₆ ∧ ∀ (t : Fin m → ℂ) (f : inducedKFinite (B := SJ) J t),
          P₆.den t • ((Q.num t).1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
            Q.den t •
              ((P₆.num t).1 ((E t).1 f) : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)
      IsHolomorphicAt HN s →
        IsNormalizedHolomorphicAt S c (B := SJ) τ J s ∧
          ∀ A Aσ, IsNormalizedValue S c (B := SJ) τ J s A → IsValueAt HN s Aσ →
            ∃ (T₁ : inducedKFinite (B := SJ) J s →ₗ[ℂ] inducedKFinite (B := SJ) J s)
              (T₂ : inducedKFinite (B := permutedShape SJ τ) (permutedBlocks (B := SJ) τ J)
                  (permutedParameter (B := SJ) τ s) →ₗ[ℂ]
                inducedKFinite (B := permutedShape S₃ σ) (permutedBlocks (B := S₃) σ wρ)
                  (permutedParameter (B := S₃) σ (wlam s))),
              T₁ ∈ HarishChandraPair.coefficientIntertwiners
                  (inducedRep (B := SJ) J s) (inducedLie (B := SJ) J s)
                  (inducedRep (B := SJ) J s) (inducedLie (B := SJ) J s) ∧
                Function.Bijective T₁ ∧
                T₂ ∈ HarishChandraPair.coefficientIntertwiners
                    (inducedRep (B := permutedShape SJ τ) (permutedBlocks (B := SJ) τ J)
                      (permutedParameter (B := SJ) τ s))
                    (inducedLie (B := permutedShape SJ τ) (permutedBlocks (B := SJ) τ J)
                      (permutedParameter (B := SJ) τ s))
                    (inducedRep (B := permutedShape S₃ σ) (permutedBlocks (B := S₃) σ wρ)
                      (permutedParameter (B := S₃) σ (wlam s)))
                    (inducedLie (B := permutedShape S₃ σ) (permutedBlocks (B := S₃) σ wρ)
                      (permutedParameter (B := S₃) σ (wlam s))) ∧
                Function.Injective T₂ ∧
                ∀ f, Aσ.1 (T₁ f) = T₂ (A.1 f)

/-- MW §I.10, p. 639, the normalized operator of segment quotients as `N_σ`, at a point, for
`GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentQuotientIntertwiningAtPointStatement : Prop :=
  SegmentQuotientIntertwiningAtPointFor ℝ realParameterSystem ∧
    SegmentQuotientIntertwiningAtPointFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
