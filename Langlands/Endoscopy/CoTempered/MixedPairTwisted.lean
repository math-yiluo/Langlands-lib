import Langlands.Endoscopy.CoTempered.MixedNormalized
import Langlands.Endoscopy.TwistedGL.MainDiagramStatement

/-! # Twisted normalized operators on two-block inductions of `GL_N(E)` -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear HarmonicAnalysis NormalizedIntertwining _root_.Polynomial
open Langlands.LocalFactor CommonClosure

universe u v z

namespace MixedOperators

section Reference

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

/-- `P` presents `r(σ, ρ, ·)⁻¹ M(σ, π, ·)`: the unnormalized operator `M(σ, π, ·)` for the
self-dual measure, divided by MW's normalizing factor built from the Rankin–Selberg pair
factors `L`, `e` of the reference blocks `ρ` on the same shape. For `ρ = π` this is
`IsNormalizedPresentation`. -/
def IsReferenceNormalizedPresentation {B : BlockShape n} (σ : Equiv.Perm (Fin B.length))
    (π ρ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 B)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∃ (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)),
    IsInversionPairFactors F ψ ν σ ρ L e ∧
      IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀ ∧
      ∀ s : Fin B.length → ℂ,
        (normalizingNumerator 𝕋 σ L s * P₀.denAt s) • P.num s =
          (P.denAt s * normalizingDenominator 𝕋 σ L e s) • P₀.num s

/-- `A` is the value at `s` of `r(σ, ρ, ·)⁻¹ M(σ, π, ·)` with an explicitly named target;
only transport by equalities of the shape, the blocks and the parameter is allowed, as in
`TwistedGL.IsNormalizedTo`. -/
def IsReferenceNormalizedTo {B D : BlockShape n} (σ : Equiv.Perm (Fin B.length))
    {π : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 B} (ρ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 B) {s : Fin B.length → ℂ}
    {τ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D} {t : Fin D.length → ℂ}
    (A : InducedMap 𝕋 B π s τ t) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ (h : permutedShape B σ = D) (hπ : HEq (permutedBlocks σ π) τ)
    (hs : HEq (permutedParameter (B := B) σ s) t), ∃ R,
    IsValueAt (IsReferenceNormalizedPresentation.{u, v} F ψ ν σ π ρ) s R ∧
    A = (inducedCast 𝕋 h hπ hs).toIntertwiningMap.comp R

variable {K : Type z} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1) (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)

/-- The three factors `I(e) ∘ N_ρ(w) ∘ θ*` of the twisted operator of
`TwistedGL.IsTwistedValue`, with the normalized operator replaced by the operator normalized
by the pair factors of the pinned pullbacks of the reference blocks `ρ`. For `ρ = π` this is
`TwistedGL.IsTwistedValue`. -/
def IsReferenceTwistedValue (D : BlockShape n) (π' π ρ : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D)
    (s : Fin D.length → ℂ) (w : Equiv.Perm (Fin D.length))
    (e : TwistedGL.BlockEquivalences 𝕋 D π' π)
    (U : induced 𝕋 D π s ≃ₗ[ℂ] induced 𝕋 D π s) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ (P : TwistedGL.PinnedPullback F c hc hcont D π s)
    (R : InducedMap 𝕋 D.reverse (TwistedGL.thetaBlocks F c hc hcont D π)
      (TwistedGL.thetaParameter s) π' s),
    IsReferenceNormalizedTo.{u, v} F ψ ν (B := D.reverse) w
        (TwistedGL.thetaBlocks F c hc hcont D ρ) R ∧
      ∀ f, U f = TwistedGL.induceBlocks 𝕋 D π' π e s (R (P.equiv.toLinearEquiv f))

end Reference

section Pair

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)

/-- The blocks `π_i ∘ θ`, each block pulled back by the pinned twist of its own rank. -/
def twistedBlocks {N : ℕ} {D : BlockShape N}
    (π : NormalizedIntertwining.Blocks.{u, max u v} (fieldData F E) D) :
    NormalizedIntertwining.Blocks.{u, max u v} (fieldData F E) D :=
  letI := (fieldData F E).topology
  letI := NormalizedIntertwining.isTopologicalRing (fieldData F E)
  fun i => SmoothRep.pullback (glTwistContinuous σ (D.size i) hσ hc) (π i)

/-- A linear automorphism `α` of `π` with `α ∘ π(g) = π(θ g) ∘ α`, as an isomorphism from
`π ∘ θ` to `π`; the pinned twist `θ` is an involution. -/
def twistEquiv {m : ℕ} (π : MixedSign.Space.{u, max u v} F E m) (α : π ≃ₗ[ℂ] π)
    (hα : letI := (fieldData F E).topology
      ∀ g x, α (π.representation g x) = π.representation (glTwist σ m hσ g) (α x)) :
    letI := (fieldData F E).topology
    letI := NormalizedIntertwining.isTopologicalRing (fieldData F E)
    (SmoothRep.pullback (glTwistContinuous σ m hσ hc) π).representation.Equiv
      π.representation :=
  letI := (fieldData F E).topology
  letI := NormalizedIntertwining.isTopologicalRing (fieldData F E)
  { toFun := α
    map_add' := α.map_add
    map_smul' := α.map_smul
    isIntertwining' := fun g => LinearMap.ext fun x => by
      have h := hα (glTwist σ m hσ g) x
      have hθ : glTwist σ m hσ (glTwist σ m hσ g) = g := (glTwist σ m hσ).left_inv g
      rw [hθ] at h
      exact h
    invFun := α.symm
    left_inv := α.left_inv
    right_inv := α.right_inv }

/-- The blocks `(P, Q)` of the ordered two-block shape `(a, b)`, as in `pairModel`. -/
abbrev pairBlocks {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u v} F E a) (Q : MixedSign.Space.{u, max u v} F E b) :
    NormalizedIntertwining.Blocks.{u, max u v} (fieldData F E) (BlockShape.ofPair a b ha hb h) :=
  Fin.cases P (Fin.cases Q finZeroElim)

/-- The block equivalences `P ∘ θ ≅ P`, `Q ∘ θ ≅ Q` given by `θ`-twisted automorphisms
`αP`, `αQ` of the blocks of the ordered two-block shape `(a, b)`. -/
def pairEquivalences {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u v} F E a) (Q : MixedSign.Space.{u, max u v} F E b)
    (αP : P ≃ₗ[ℂ] P)
    (hP : letI := (fieldData F E).topology
      ∀ g x, αP (P.representation g x) = P.representation (glTwist σ a hσ g) (αP x))
    (αQ : Q ≃ₗ[ℂ] Q)
    (hQ : letI := (fieldData F E).topology
      ∀ g x, αQ (Q.representation g x) = Q.representation (glTwist σ b hσ g) (αQ x)) :
    TwistedGL.BlockEquivalences (fieldData F E) (BlockShape.ofPair a b ha hb h)
      (twistedBlocks.{u, v} σ hσ hc (pairBlocks.{u, v} ha hb h P Q)) (pairBlocks.{u, v} ha hb h P Q) :=
  Fin.cases (twistEquiv.{u, v} σ hσ hc P αP hP)
    (Fin.cases (twistEquiv.{u, v} σ hσ hc Q αQ hQ) finZeroElim)

/-- `U` is the twisted normalized operator `I(α) ∘ N(w) ∘ θ*` at the exponents `(0, 0)` on
`P × Q` for the ordered two-block shape `(a, b)`, `w` the transposition of the two blocks,
with block actions `αP`, `αQ`, normalized by the pair factors of the reference blocks
`(ρP, ρQ)`. -/
def IsPairTwistedValue (ψW : AdditiveCharacter F E)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P ρP : MixedSign.Space.{u, max u v} F E a) (Q ρQ : MixedSign.Space.{u, max u v} F E b)
    (αP : P ≃ₗ[ℂ] P)
    (hP : letI := (fieldData F E).topology
      ∀ g x, αP (P.representation g x) = P.representation (glTwist σ a hσ g) (αP x))
    (αQ : Q ≃ₗ[ℂ] Q)
    (hQ : letI := (fieldData F E).topology
      ∀ g x, αQ (Q.representation g x) = Q.representation (glTwist σ b hσ g) (αQ x))
    (U : pairModel.{u, v} ha hb h P Q 0 0 ≃ₗ[ℂ] pairModel.{u, v} ha hb h P Q 0 0) : Prop :=
  IsReferenceTwistedValue.{u, v} (E.asPadicField (p := p)) ψW ν (K := F.Carrier) σ hσ hc
    (BlockShape.ofPair a b ha hb h) (twistedBlocks.{u, v} σ hσ hc (pairBlocks.{u, v} ha hb h P Q))
    (pairBlocks.{u, v} ha hb h P Q) (pairBlocks.{u, v} ha hb h ρP ρQ) ![0, 0]
    (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))
    (pairEquivalences.{u, v} σ hσ hc ha hb h P Q αP hP αQ hQ) U

end Pair

end MixedOperators

end Langlands.Endoscopy.CoTempered
