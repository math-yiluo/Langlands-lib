import Langlands.Endoscopy.Classification.LocalPlaneSign
import Langlands.Representation.Aubert.WholeShape
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Filtration.ExactConstituentMultiplicity

/-! # A distinct Borel constituent determines the GL₂ terminal quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep
open Langlands.Parabolic Langlands.VirtualRepresentation
open SmoothRep.FiniteLengthGrothendieckGroup SmoothRep.IrreducibleGrothendieckProof
open scoped Classical
universe b d
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    {n : ℕ} (X : GLComplex.{b,d} H n)

/-- A different irreducible constituent in normalized induction from
the normalized Jacquet module along the complete flag. -/
def BorelConstituent :
    letI := H.topology
    SmoothRep.{0,b,max b d} ℂ (GeneralLinear n E.Carrier) → Prop :=
  letI := H.topology
  fun Z => Z.IsIrreducible ∧ ¬ Nonempty (X.A ≅ Z) ∧
    IsSubquotient Z (finiteTerm.{b,d} E H (shape (n := n) Finset.univ) X.A X.finite).val

private theorem two_shapes [Fintype (BlockShape 2)] :
    (Finset.univ : Finset (BlockShape 2)) =
      {shape (n := 2) ∅, shape (n := 2) Finset.univ} := by
  have he : shape (n := 2) ∅ ≠ shape (n := 2) Finset.univ := by
    intro h
    have hi := congrArg BlockShape.length h
    rw [shape_length _ (by decide), shape_length _ (by decide), Finset.card_empty,
      Finset.card_univ, Fintype.card_fin] at hi
    exact absurd hi (by decide)
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_pair he, Fintype.card_congr (BlockShape.cutEquiv 2), Fintype.card_finset,
    Fintype.card_fin]
  decide

set_option maxHeartbeats 700000 in
private theorem two_terms (Y : GLComplex.{b,d} H 2) :
    letI := H.topology
    alternatingOperator.{b,d} E H 2
        (GeneralLinear.finiteLengthClass 2 E.Carrier Y.A Y.finite) =
      -ofRepresentation Y.A Y.finite +
        ofObject (finiteTerm.{b,d} E H (shape (n := 2) Finset.univ) Y.A Y.finite) := by
  let := H.topology
  let : Fintype (BlockShape 2) := Fintype.ofFinite _
  let B := shape (n := 2) ∅
  let C := shape (n := 2) Finset.univ
  have hB : B.length = 1 := shape_length _ (by decide)
  have hC : C.length = 2 := by
    unfold C
    rw [shape_length _ (by decide), Finset.card_univ, Fintype.card_fin]
  have hne : B ≠ C := fun h => by rw [h, hC] at hB; contradiction
  have hj := normalizedJacquetK0_hasFiniteLength.{b,d} E H C Y.A Y.finite
  have ht := normalizedInductionJacquet_hasFiniteLength.{b,d} E H Y.A Y.finite C
  rw [alternatingOperator_eq_sum, two_shapes, Finset.sum_pair hne,
    inductionJacquetK0_of_length_eq_one E H B hB, hB, show 2 - C.length = 0 by omega,
    show (-1 : ℤ) ^ (2 - 1) = -1 by decide]
  rw [pow_zero, one_smul, neg_one_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.id_apply, LinearMap.comp_apply,
    normalizedJacquetK0_finiteLengthClass E H C Y.A Y.finite hj,
    normalizedInductionK0_finiteLengthClass E H C _ hj ht]
  rfl

private theorem simple_coeff {G : Type b} [Group G] [TopologicalSpace G]
    {A Z : SmoothRep.{0,b,d} ℂ G} (f : A.HasFiniteLength) (hA : A.IsIrreducible)
    (hZ : Z.IsIrreducible) :
    factorMap (ofRepresentation A f) (irreducibleIsoClass Z hZ) =
      if Nonempty (A ≅ Z) then 1 else 0 := by
  rw [factorMap_ofRepresentation, compositionFactors_irreducible A hA, generator,
    Finsupp.single_apply, irreducibleIsoClass_eq_iff]

set_option maxHeartbeats 900000 in
theorem borel_last (hn : n = 2) (B : BlockShape n) (hs : X.Supported B) :
    letI := H.topology
    X.A.IsIrreducible → ∀ Z, X.BorelConstituent Z →
      B.length = 2 ∧ Nonempty ((X.last (B.length - 1)).val ≅ Z) := by
  subst n
  let := H.topology
  intro hA Z hZ
  obtain ⟨hir, hne, hsub⟩ := hZ
  let M := finiteTerm.{b,d} E H (shape (n := 2) Finset.univ) X.A X.finite
  let N := X.last (B.length - 1)
  have hi := X.irreducible_last B hs hA
  have hp := (factorMap_coefficient_pos_iff M.val M.property Z hir).mpr hsub
  have h := X.signed_class B hs
  rw [two_terms] at h
  have ha := congrArg (fun t => factorMap t (irreducibleIsoClass Z hir)) h
  change factorMap (((-1 : ℤ) ^ (2 - B.length)) •
    (-ofRepresentation X.A X.finite + ofRepresentation M.val M.property))
    (irreducibleIsoClass Z hir) =
      factorMap (ofRepresentation N.val N.property) (irreducibleIsoClass Z hir) at ha
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_add, Finsupp.add_apply, map_neg,
    Finsupp.neg_apply, simple_coeff _ hA hir, ite_eq_right hne, neg_zero, zero_add,
    simple_coeff _ hi hir] at ha
  have hpos := CuspidalSupport.length_pos_of_pos B (by decide)
  have hle := B.length_le
  have hk : B.length = 1 ∨ B.length = 2 := by omega
  rcases hk with hk | hk
  · rw [hk, show 2 - 1 = 1 by decide, pow_one, neg_one_mul] at ha
    split at ha <;> omega
  · rw [show 2 - B.length = 0 by omega, pow_zero, one_mul] at ha
    refine ⟨hk, ?_⟩
    by_contra he
    rw [ite_eq_right he] at ha
    omega

end Langlands.Endoscopy.TwistedAubert.GLComplex

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open _root_.CategoryTheory AubertFamily TwistedAubert
universe u v w i g a b d o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max b d,o} K}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {D : Transfers.{u,v,w,i,g,max b d,o,a} B} {x : Key K} {s : B.Swap x}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,max b d,o,a,b,d} D s H)

private theorem iso_hom_ne_zero {G : Type b} [Group G] [TopologicalSpace G]
    {A Z : SmoothRep.{0,b,d} ℂ G} (e : A ≅ Z) (hZ : Z.IsIrreducible) :
    SmoothRep.hom e.hom ≠ 0 := by
  let : Nontrivial Z :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) Z.representation.asModule
  obtain ⟨z,hz⟩ := exists_ne (0 : Z)
  have h := congrArg (fun f => SmoothRep.hom f z) e.inv_hom_id
  change SmoothRep.hom e.hom (SmoothRep.hom e.inv z) = z at h
  intro he
  rw [he] at h
  exact hz h.symm

def OtherBorel : Prop :=
  letI := H.topology
  Y.X.BorelConstituent (SmoothRep.pullback Y.target ((D.gl x).glGroup.model (D.gl x).rep))

theorem detects_borel (h : Y.PlaneExtensions) (hz : Y.OtherBorel) : Y.Detects (-1) := by
  let := H.topology
  obtain ⟨hk, ⟨e⟩⟩ :=
    Y.X.borel_last h.1 Y.shape Y.supported Y.irreducible_input _ hz
  exact Y.detects_plane h hk (SmoothRep.hom e.hom) (iso_hom_ne_zero e hz.1)

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
