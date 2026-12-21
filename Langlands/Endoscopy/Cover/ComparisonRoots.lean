import Langlands.Endoscopy.TransferFactor.MaximalTorus

/-! # Root tuples and the second factor of the endoscopic comparison

Kaletha, *Covers of reductive groups and functoriality*, §4.1 and the proof of
Proposition 4.5.1. We use the Galois orbits in the Langlands–Shelstad product.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v w

section Tuples

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (S : Finset X)

/-- A tuple representing a lift above `γ`, with coordinates also on asymmetric orbits.
Only coordinates on `S` matter. This describes representatives, before adjoining a free sign. -/
structure IsRootTuple (γ : Multiplicative X →* Kˣ) (x : X → Kˣ) : Prop where
  galois : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ S, (x (ρ σ α) : K) = σ (x α : K)
  ratio : ∀ α ∈ S, (x α : K) / (x (-α) : K) = rootValue γ α

/-- The value of the χ-data character on a tuple, using one coordinate per Galois orbit. -/
def tupleChi (χ : X → Kˣ → ℂˣ) (x : X → Kˣ) : ℂˣ :=
  ∏ O ∈ orbits ρ S, χ O.out (x O.out)

open Classical in
/-- The product of the quadratic signs comparing two representatives above the same point. -/
def tupleSign (x y : X → Kˣ) : ℂˣ :=
  ∏ O ∈ orbits ρ S, if IsSymmetric ρ O.out then
    (if IsRootNorm ρ O.out (x O.out / y O.out) then 1 else -1) else 1

end Tuples

open Classical in
/-- The `Δ_II` calculation of Proposition 4.5.1 on the roots outside `H`.
The `a`-data on the symmetric part are the differences of the lift coordinates. -/
def ComparisonRootsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ H) (f : U ≅ T),
    IsConnectedReductive G → IsConnectedReductive H → IsMaximalTorus i → IsMaximalTorus j →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp →
    ∀ (γH : Lie.AffinePoints U.toGrp F) (a : splitCharacters F K T → Kˣ)
      (χ : splitCharacters F K T → Kˣ → ℂˣ),
    let ρ := characterLattice.galoisRepresentation F K T
    let R := rootFinset K i
    let S := R \ rootFinsetFrom K i j f.hom
    let γ := pointValues F K T (pointImage f.hom γH)
    IsADatum ρ R a → IsChiDatum ρ R χ → (∀ α ∈ S, rootValue γ α ≠ 1) →
    (∃ y, IsRootTuple ρ S γ y ∧ ∀ α ∈ S, (y α : K) - (y (-α) : K) = a α) ∧
    (∀ x y, IsRootTuple ρ S γ x → IsRootTuple ρ S γ y →
      tupleChi ρ S χ x / tupleChi ρ S χ y = tupleSign ρ S x y) ∧
    (∀ x, IsRootTuple ρ S γ x →
      (∀ α ∈ S, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = a α) →
      deltaIIOf K i j f.hom a χ γH = (tupleChi ρ S χ x : ℂ)) ∧
    ∀ x, IsRootTuple ρ S γ x → ∃ b, IsADatum ρ R b ∧
      (∀ α ∉ S, b α = a α) ∧ (∀ α ∈ S, (x α : K) - (x (-α) : K) = b α) ∧
      deltaIIOf K i j f.hom b χ γH = (tupleChi ρ S χ x : ℂ)

end Langlands.Endoscopy.Cover
