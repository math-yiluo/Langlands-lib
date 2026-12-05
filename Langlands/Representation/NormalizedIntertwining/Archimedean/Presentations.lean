import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor

/-!
# Products and segment quotients of blocks of `GL_n(ℝ)` and `GL_n(ℂ)`

Relations used to present irreducible representations as in Mœglin–Waldspurger (1989): a block
is isomorphic, as a `(𝔤, K)`-module, to a normalized induction `τ_1[v_1] × ⋯ × τ_q[v_q]`; a
block is MW's `J(δ, a, b)` (§I.5, p. 612), the irreducible quotient of
`δ[b] × δ[b - 1] × ⋯ × δ[a]`; and a `(𝔤, K)`-module is isomorphic to the image of a map of
`(𝔤, K)`-modules. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

/-- The block shape `(d, …, d)` of `n = (k + 1) d`, with `k + 1` blocks of size `d`. -/
def repeatedShape {n : ℕ} (k d : ℕ) (hd : 0 < d) (h : (k + 1) * d = n) : BlockShape n where
  length := k + 1
  size _ := d
  positive _ := hd
  sum_eq := by simp [← h]

/-- The block `π` of `GL_n(F)` is isomorphic to `τ_1[v_1] × ⋯ × τ_q[v_q]`: some bijective map
of `(𝔤, K)`-modules carries `I(τ, v)` onto the `(𝔤, K)`-module of `π`. -/
def IsProductPresentation {n : ℕ} (π : Block F n) (C : BlockShape n) (τ : Blocks F C)
    (v : Fin C.length → ℝ) : Prop :=
  ∃ T : inducedKFinite τ (fun l => (v l : ℂ)) →ₗ[ℂ] π.KFinite,
    T ∈ HarishChandraPair.coefficientIntertwiners (inducedRep τ fun l => (v l : ℂ))
      (inducedLie τ fun l => (v l : ℂ)) π.gkRep π.gkLie ∧ Function.Bijective T

/-- The block `J` of `GL_n(F)`, `n = (k + 1) d`, is MW's `J(δ, a, a + k)` for a block `δ` of
`GL_d(F)` (§I.5, p. 612): its `(𝔤, K)`-module is irreducible and admissible and is a quotient
of `δ[a + k] × δ[a + k - 1] × ⋯ × δ[a]`, through a surjective map of `(𝔤, K)`-modules. -/
def IsSegmentQuotient {n d : ℕ} (J : Block F n) (δ : Block F d) (k : ℕ) (hd : 0 < d)
    (h : (k + 1) * d = n) (a : ℝ) : Prop :=
  J.IsIrreducibleAdmissible ∧
    ∃ q : inducedKFinite (B := repeatedShape k d hd h) (fun _ => δ)
        (fun c => ((a + k - (c : ℕ) : ℝ) : ℂ)) →ₗ[ℂ] J.KFinite,
      q ∈ HarishChandraPair.coefficientIntertwiners
          (inducedRep (B := repeatedShape k d hd h) (fun _ => δ)
            (fun c => ((a + k - (c : ℕ) : ℝ) : ℂ)))
          (inducedLie (B := repeatedShape k d hd h) (fun _ => δ)
            (fun c => ((a + k - (c : ℕ) : ℝ) : ℂ)))
          J.gkRep J.gkLie ∧ Function.Surjective q

section Range

universe uK uL uU uV uW

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {U : Type uU} [AddCommGroup U] [Module ℂ U] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The `(𝔤, K)`-module `(ρ, π)` is isomorphic to the image of the linear map `A : U → W` into
the `(𝔤, K)`-module `(ρ', π')`: some injective map of `(𝔤, K)`-modules `V → W` has the same
image as `A`. -/
def IsIsomorphicToRange (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρ' : Representation ℂ K W) (π' : L →ₗ⁅ℂ⁆ Module.End ℂ W) (A : U →ₗ[ℂ] W) : Prop :=
  ∃ T : V →ₗ[ℂ] W, T ∈ HarishChandraPair.coefficientIntertwiners ρ π ρ' π' ∧
    Function.Injective T ∧
    LinearMap.range T = LinearMap.range A

end Range

/-- The image of a map of `(𝔤, K)`-modules `A` out of `(ρ, π)` is irreducible: its kernel is a
maximal proper `(𝔤, K)`-submodule. -/
def HasIrreducibleImage {K : Type} [Group K] {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (A : V →ₗ[ℂ] W) : Prop :=
  LinearMap.ker A ≠ ⊤ ∧
    ∀ R : Submodule ℂ V, IsGKSubmodule ρ π R → LinearMap.ker A ≤ R → R = LinearMap.ker A ∨ R = ⊤

end Langlands.NormalizedIntertwining.Archimedean
