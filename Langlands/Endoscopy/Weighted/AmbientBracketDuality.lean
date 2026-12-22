import Langlands.Endoscopy.Weighted.GradedSl2Surjectivity
import Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity
import Langlands.Endoscopy.Weighted.InvariantWeightPairingProof

/-! # Positive-weight bracket surjectivity from an invariant pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

section Duality

open Module

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Duality for an `ad X`-skew bilinear form. Let `ad X` map `P` into `Q` and
`R` into `S`. Suppose `B` pairs `Q` injectively against `R`, pairs `S` injectively
against `P` from the right, and `ad X` is injective on `R`. Then `ad X` maps `P`
onto `Q`. -/
theorem exists_lie_eq_of_skew_pairing (B : LinearMap.BilinForm K L) (X : L)
    (hinv : ∀ a b : L, B ⁅X, a⁆ b = -B a ⁅X, b⁆)
    {P Q R S : Submodule K L} [FiniteDimensional K Q] [FiniteDimensional K R]
    (hPQ : ∀ a ∈ P, ⁅X, a⁆ ∈ Q) (hRS : ∀ b ∈ R, ⁅X, b⁆ ∈ S)
    (hQ : ∀ y ∈ Q, (∀ b ∈ R, B y b = 0) → y = 0)
    (hS : ∀ c ∈ S, (∀ a ∈ P, B a c = 0) → c = 0)
    (hR : ∀ b ∈ R, ⁅X, b⁆ = 0 → b = 0) :
    ∀ y ∈ Q, ∃ z ∈ P, ⁅X, z⁆ = y := by
  let adX : L →ₗ[K] L := LieAlgebra.ad K L X
  let W : Submodule K L := P.map adX
  have hWQ : W ≤ Q := by
    rintro _ ⟨a, ha, rfl⟩
    exact hPQ a ha
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWQ
  -- `R` embeds into the dual of `W`.
  let φ : R →ₗ[K] Module.Dual K W := (B.flip.domRestrict R).compl₂ W.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    have hb' : ∀ w ∈ W, B w b = 0 := fun w hw =>
      LinearMap.congr_fun hb ⟨w, hw⟩
    have hc : ⁅X, (b : L)⁆ = 0 := by
      refine hS _ (hRS _ b.2) fun a ha => ?_
      have h := hb' (adX a) ⟨a, ha, rfl⟩
      have h' : B ⁅X, a⁆ b = 0 := h
      rw [hinv] at h'
      exact neg_eq_zero.mp h'
    exact Subtype.ext (hR _ b.2 hc)
  -- `Q` embeds into the dual of `R`.
  let ψ : Q →ₗ[K] Module.Dual K R := (B.domRestrict Q).compl₂ R.subtype
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact Subtype.ext (hQ _ y.2 fun b hb => LinearMap.congr_fun hy ⟨b, hb⟩)
  have h1 : Module.finrank K Q ≤ Module.finrank K R := by
    have := LinearMap.finrank_le_finrank_of_injective hψ
    rwa [Subspace.dual_finrank_eq] at this
  have h2 : Module.finrank K R ≤ Module.finrank K W := by
    have := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Subspace.dual_finrank_eq] at this
  have hWeq : W = Q := Submodule.eq_of_le_of_finrank_le hWQ (h1.trans h2)
  intro y hy
  rw [← hWeq] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, rfl⟩

end Duality

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Positive-weight surjectivity of `ad X` from an invariant pairing of opposite
weight spaces. Let `X` have `ν`-weight `2`. Let `B` be symmetric and `ad X`-skew, and let
it pair each nonzero weight space injectively against the opposite one. If no nonzero
vector of negative weight commutes with `X`, then every vector of weight `i + 2` with
`i ≥ 1` has the form `⁅z, X⁆`. -/
theorem bracket_surjective_of_skew_pairing
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (B : LinearMap.BilinForm k (Additive (lieKernel G k)))
    {X : Additive (lieKernel G k)}
    (hsymm : ∀ a b, B a b = B b a)
    (hinv : ∀ a b, B ⁅X, a⁆ b = -B a ⁅X, b⁆)
    (hx : X ∈ weightSpace ν (Gm.powerHom _ 2))
    (hpair : ∀ w : ℤ, w ≠ 0 → ∀ a ∈ weightSpace ν (Gm.powerHom _ w),
      (∀ b ∈ weightSpace ν (Gm.powerHom _ (-w)), B a b = 0) → a = 0)
    (hcent : ∀ w : ℤ, w < 0 → ∀ c ∈ weightSpace ν (Gm.powerHom _ w),
      ⁅c, X⁆ = 0 → c = 0)
    {i : ℤ} (hi : 1 ≤ i) {y : Additive (lieKernel G k)}
    (hy : y ∈ weightSpace ν (Gm.powerHom _ (i + 2))) :
    ∃ z : Additive (lieKernel G k), ⁅z, X⁆ = y := by
  have : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  have hshift : ∀ n : ℤ, ∀ a ∈ weightSpace ν (Gm.powerHom _ n),
      ⁅X, a⁆ ∈ weightSpace ν (Gm.powerHom _ (n + 2)) := by
    intro n a ha
    rw [show n + 2 = 2 + n by ring, map_add]
    exact Lie.lie_mem_weightSpace_add ν hx ha
  have hmem : -y ∈ weightSpace ν (Gm.powerHom _ (i + 2)) := Submodule.neg_mem _ hy
  obtain ⟨z, -, hz⟩ := exists_lie_eq_of_skew_pairing B X hinv
    (P := weightSpace ν (Gm.powerHom _ i))
    (Q := weightSpace ν (Gm.powerHom _ (i + 2)))
    (R := weightSpace ν (Gm.powerHom _ (-(i + 2))))
    (S := weightSpace ν (Gm.powerHom _ (-i)))
    (fun a ha => hshift i a ha)
    (fun b hb => by
      have := hshift _ b hb
      rwa [show -(i + 2) + 2 = -i by ring] at this)
    (fun y' hy' h => hpair (i + 2) (by omega) y' hy' h)
    (fun c hc h => hpair (-i) (by omega) c hc (fun a ha => by
      rw [hsymm]
      exact h a (by rwa [neg_neg] at ha)))
    (fun b hb h => hcent (-(i + 2)) (by omega) b hb (by rw [← lie_skew, h, neg_zero]))
    (-y) hmem
  exact ⟨z, by rw [← lie_skew, hz, neg_neg]⟩

/-- An invariant pairing of opposite weight spaces gives ambient bracket surjectivity. -/
theorem ambientBracketSurjectivity_of_invariantWeightPairing
    (hpair : InvariantWeightPairingStatement.{u}) :
    AmbientBracketSurjectivityStatement.{u} := by
  intro k _ G _ hG N hN hrk ν X hx hcent i hi y hy
  have : Smooth G.X.hom := IsConnectedReductive.smooth hG
  obtain ⟨B, hsymm, hinv, hB⟩ := hpair k G hG N hN hrk
  exact bracket_surjective_of_skew_pairing ν B hsymm (hinv X) hx (hB ν) hcent hi hy

/-- **Ambient bracket surjectivity** at the primes of `WaldspurgerGood`, with the Killing form
as the invariant pairing. -/
theorem ambientBracketSurjectivity : AmbientBracketSurjectivityStatement.{u} :=
  ambientBracketSurjectivity_of_invariantWeightPairing invariantWeightPairing

end Langlands.Endoscopy.Weighted.GradedNilpotent
