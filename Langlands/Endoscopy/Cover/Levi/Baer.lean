import Langlands.Endoscopy.Cover.Levi.BaerCoordinates
import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.GroupTheory.ExtensionFunctoriality

/-! # The Baer sum for a partition of a signed Galois set -/

noncomputable section
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
  (e : (I ⊕ J) ≃ R)

/-- Multiplication of the two signs and juxtaposition of all other coordinates. -/
def Joined (p : A.FullTuple) (q : B.FullTuple) (z : D.FullTuple) : Prop :=
  z.1 = p.1 * q.1 ∧ z.2.val.1 = p.2.val.1 ∧ z.2.val.1 = q.2.val.1 ∧
  (∀ i, z.2.val.2 (e (.inl i)) = p.2.val.2 i) ∧
  (∀ j, z.2.val.2 (e (.inr j)) = q.2.val.2 j)

/-- A pair over the same rational point. -/
abbrev Pairs := Pullback A.projection B.projection

/-- Two independent central signs before taking the sum. -/
def pairSigns (a b : rootsOfUnity 2 ℂ) : A.Pairs B :=
  ⟨(A.inl a, B.inl b), (map_one A.forgetLift).trans (map_one B.forgetLift).symm⟩

variable [TopologicalSpace F] [TopologicalSpace K]

/-- The original inclusion and projection, packaged as an extension. -/
def extension (h : D.IsDoubleCover) :
    GroupExtension (rootsOfUnity 2 ℂ) D.DoubleCover (Lie.AffinePoints T.toGrp F) where
  inl := D.inl
  rightHom := D.projection
  inl_injective := h.2.2.2.2.2.1.isClosedEmbedding.injective
  rightHom_surjective := h.2.2.2.2.2.1.isOpenQuotientMap.surjective
  range_inl_eq_ker_rightHom := (MonoidHom.mulExact_iff.mp h.2.2.2.2.2.1.mulExact).symm

theorem extension_central (h : D.IsDoubleCover) :
    (D.extension h).inl.range ≤ Subgroup.center D.DoubleCover :=
  fun x _ => Subgroup.mem_center_iff.mpr fun y => mul_comm y x

variable (hA : A.IsDoubleCover) (hB : B.IsDoubleCover) (hD : D.IsDoubleCover)

/-- The Baer sum with its quotient topology. -/
abbrev SumCover := BaerSum (A.extension hA) (B.extension hB)
  (A.extension_central hA) (B.extension_central hB)

/-- The projection to the Baer sum. -/
abbrev sumQuotient : A.Pairs B →* A.SumCover B hA hB :=
  baerSumQuotient (A.extension hA) (B.extension hB)
    (A.extension_central hA) (B.extension_central hB)

/-- The Baer sum with the standard kernel inclusion from the first factor. -/
abbrev sumExtension : GroupExtension (rootsOfUnity 2 ℂ) (A.SumCover B hA hB)
    (Lie.AffinePoints T.toGrp F) := baerSumExtension (A.extension hA) (B.extension hB)
  (A.extension_central hA) (B.extension_central hB)

/-- A continuous comparison of extensions specified on representatives. -/
structure BaerComparison where
  equiv : A.SumCover B hA hB ≃ₜ* D.DoubleCover
  base : ∀ x, (D.extension hD).rightHom (equiv x) = (A.sumExtension B hA hB).rightHom x
  sign : ∀ a, equiv ((A.sumExtension B hA hB).inl a) = D.inl a
  join : ∀ (p : A.FullTuple) (q : B.FullTuple) (h : p.2.val.1 = q.2.val.1),
    ∃ z : D.FullTuple, A.Joined B D e p q z ∧
      equiv (A.sumQuotient B hA hB ⟨(A.present p, B.present q), h⟩) = D.present z
  products : ∀ p q z, A.Joined B D e p q z →
    D.orbitProduct D.normSign (D.sampleLift z.2) =
      A.orbitProduct A.normSign (A.sampleLift p.2) * B.orbitProduct B.normSign (B.sampleLift q.2) ∧
    ∀ χ, D.IsCharacterFamily χ → D.orbitProduct χ (D.sampleLift z.2) =
      A.orbitProduct (fun i => χ (e (.inl i))) (A.sampleLift p.2) *
      B.orbitProduct (fun j => χ (e (.inr j))) (B.sampleLift q.2)

namespace BaerComparison

variable {A B D e hA hB hD} (c : A.BaerComparison B D e hA hB hD)

/-- Pass directly from a pair to the union cover. -/
def merge : A.Pairs B →* D.DoubleCover :=
  c.equiv.toMulEquiv.toMonoidHom.comp (A.sumQuotient B hA hB)

/-- The quotient, fibre and sign identities for a comparison. -/
def Laws : Prop :=
  IsOpenQuotientMap c.merge ∧
  (∀ x, D.projection (c.merge x) = A.projection x.val.1 ∧
    D.projection (c.merge x) = B.projection x.val.2) ∧
  (∀ a b, c.merge (A.pairSigns B a b) = D.inl (a * b)) ∧
  c.merge.ker = baerSumRelation (A.extension hA) (B.extension hB)
    (A.extension_central hA) (B.extension_central hB) ∧
  ∀ x, x ∈ c.merge.ker ↔ ∃ a, A.pairSigns B a a = x

end BaerComparison
end CoverDatum

/-- Disjoint union in Kaletha, Remark 6.4.6, with both central signs tracked. -/
def BaerDecompositionStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus T.toGrp)
    {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
    (A : CoverDatum F K T I) (B : CoverDatum F K T J) (D : CoverDatum F K T R)
    (e : (I ⊕ J) ≃ R), A.IsPartition B D e →
    ∀ (hA : A.IsDoubleCover) (hB : B.IsDoubleCover) (hD : D.IsDoubleCover),
    ∃! c : A.BaerComparison B D e hA hB hD, c.Laws

end Langlands.Endoscopy.Cover
