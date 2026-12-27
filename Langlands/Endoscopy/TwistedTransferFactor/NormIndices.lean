import Langlands.Endoscopy.TwistedTransferFactor.ScaledNorm

/-! # Root indices for the comparison of χ-data -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus LocalDuality SplittingFrame

universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable {U : Type u} {V : Type v}

/-- Indices contributing a root. -/
def indexSupport (R : Finset U) (m : U → ℕ) : Finset U := R.filter (fun x => 0 < m x)

/-- The image with zero multiplicities omitted. -/
def indexImage (R : Finset U) (m : U → ℕ) (f : U → V) : Finset V :=
  (indexSupport R m).image f

variable {F : Type w} {K : Type z} [Field F] [Field K] [Algebra F K]
  [AddCommGroup U] [AddCommGroup V]

/-- A signed equivariant injection on the positive support of a multiplicity function. -/
structure SignedIndex (ρ : Representation ℤ (K ≃ₐ[F] K) U)
    (τ : Representation ℤ (K ≃ₐ[F] K) V) (R : Finset U) (m : U → ℕ) (f : U → V) : Prop where
  source : IsGaloisRootSet ρ R
  target : IsGaloisRootSet τ (indexImage R m f)
  fixed : ∀ σ, ∀ x ∈ R, m (ρ σ x) = m x
  even : ∀ x ∈ R, m (-x) = m x
  equiv : ∀ σ, ∀ x ∈ indexSupport R m, f (ρ σ x) = τ σ (f x)
  neg : ∀ x ∈ indexSupport R m, f (-x) = -f x
  inj : Set.InjOn f ↑(indexSupport R m)

/-- The character on a given ray with the specified integral multiplicity. -/
def scaledRoot (N : U → V) (m : U → ℕ) (x : U) : V := m x • N x

end

namespace RootValues

variable {K V : Type u} [Field K] [AddCommGroup V] (D : RootValues K V)

/-- Multiplicity for the system attached to the fixed dual group. -/
def gScale (x : V) : ℕ := if typeTwo D.R x then 2 else 1

/-- Multiplicity for the endoscopic system on the same indivisible indices.
A type R3 root contributes at the index of its half. -/
def hScale (x : V) : ℕ :=
  if D.n x = 1 then D.gScale x else if typeTwo D.R x ∧ D.n x = -1 then 1 else 0

end RootValues

/-- Signed injections for both systems, the KS exponent as their difference,
and an alternative description of the endoscopic image using all restricted roots. -/
def NormIndicesStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a) (t : TorusPoints K T)
    (s : DualPoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
    RationalModuloTwist K θ t → GaloisModuloTwist K θ s →
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    let τ := characterLattice.galoisRepresentation F K T
    let D := X.rootValues t s
    let R := indivisible D.R
    SignedIndex ρ τ R D.gScale (scaledRoot X.rootSum D.gScale) ∧
    SignedIndex ρ τ R D.hScale (scaledRoot X.rootSum D.hScale) ∧
    (∀ x, D.gScale x = D.hScale x + normExponent (typeTwo D.R x) (D.n x)) ∧
    indexImage R D.hScale (scaledRoot X.rootSum D.hScale) =
      (D.R.filter (ComesFromH D.R D.n)).image (scaledRoot X.rootSum D.gScale)

end Langlands.Endoscopy.TwistedTransferFactor
