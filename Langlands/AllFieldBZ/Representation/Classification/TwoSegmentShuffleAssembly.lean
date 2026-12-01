import Langlands.AllFieldBZ.Representation.Classification.TwoSegmentShufflePieces
import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeJacquetProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.UniformJacquetVanishingProof
import Langlands.Representation.Classification.TwoSegmentShuffleAssembly

/-! The full shuffle filtration of the Jacquet module of two segment socles. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.TwoSegmentShuffle

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.Classification (shuffleExponent)
open Langlands.Classification.TwoSegmentShuffle (card_shuffles)
open Langlands.CuspidalSupport (objectFiltrationAt IsLeviQuasicuspidal)
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)

universe uF uV uW

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

set_option maxHeartbeats 650000 in
private theorem segmentJacquet_subsingleton_of_not_dvd
    (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentSocle Δ π) (C : BlockShape Δ.degree) (j : Fin C.length)
    (hdiv : ¬ Δ.rank ∣ C.size j) :
    letI := T.topology
    Subsingleton ((T.normalizedJacquetFunctor C).obj π) := by
  let _ := T.topology
  obtain ⟨A, _, _, f, hf, _⟩ := hπ
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let factors := T.segmentFactor Δ A
  let σ := FiniteTensor.externalSmoothObject (fun i => (factors i).obj)
  have hσ : IsLeviQuasicuspidal B σ.representation :=
    (Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor.{uV,uF}
      F T Δ.degree Δ.degree_pos B factors).2.2
  have hsub : SmoothRep.IsSubquotient π (T.segmentInduced Δ A) :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom f, hf⟩
  have hV : Langlands.AllFieldBZ.CuspidalSupport.UniformJacquetVanishingStatement.{uF,uV} F T :=
    Langlands.AllFieldBZ.CuspidalSupport.uniformJacquetVanishing F T
  exact hV
    Δ.degree Δ.rank B C (fun _ => rfl) j hdiv σ hσ π hsub

/-- Source refinements with a block of nondivisible size contribute zero. -/
theorem geometricPiece_subsingleton_of_not_dvd {n : ℕ}
    (d : SegmentProductDatum.{uV,uF} T n) (hsoc : d.HasSegmentSocles) (r : ℕ)
    (hrank : ∀ j, (d.segments j).rank = r) (C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement d.shape) (R : BlockRefinement C)
    (hS : sourceLevi F.Carrier d.shape C w = refinedLevi F.Carrier d.shape S)
    (hR : sourceLevi F.Carrier C d.shape w⁻¹ = refinedLevi F.Carrier C R)
    (hdiv : ¬ ∀ j i, r ∣ (S j).size i) :
    letI := T.topology
    Subsingleton ((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape C w S R hS hR).obj
      (FiniteTensor.externalSmoothObject d.blocks)) := by
  let _ := T.topology
  push Not at hdiv
  obtain ⟨j, i, hji⟩ := hdiv
  apply SegmentEdge.geometricPiece_subsingleton T d.shape C w S R hS hR
  apply SegmentEdge.refinedJacquet_external_subsingleton T d.shape S d.blocks j
  exact segmentJacquet_subsingleton_of_not_dvd F T (d.segments j) (d.blocks j) (hsoc j) (S j) i
    (by rwa [hrank j])

/-- Each ordered tensor of the shuffle's supercuspidal factors is irreducible. -/
theorem shuffleTensor_isIrreducible {r : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (m : ℕ) (hm : 0 < m) (S : Finset (Fin m)) (a₀ a₁ : ℝ) :
    letI := T.topology
    Representation.IsIrreducible
      (FiniteTensor.externalSmoothObject (shuffleFactors T A S a₀ a₁)).representation := by
  let _ := T.topology
  exact (Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor.{uV,uF} F T
    (m * r) (Nat.mul_pos hm hr) (BlockShape.uniform m r hr)
    (fun i => twistedFactor T A (shuffleExponent S a₀ a₁ i))).1

set_option maxHeartbeats 1600000 in
/-- The shuffle Jacquet multiplicities of two segment socles, given the
identification of every geometric piece with divisible source refinement with
its shuffle tensor. The rank and size equalities record the shape of `d`. -/
theorem shuffleJacquet_of_pieces :
    letI := T.topology
    ∀ (ρ : CuspidalDatum.{uV, uF} T)
      (A : SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := ρ.rank))
      (a₀ a₁ : ℝ) (m₀ m₁ : ℕ)
      (d : T.SegmentProductDatum.{uV, uF} ((m₀ + m₁) * ρ.rank)) (h₂ : d.length = 2),
      d.HasSegmentSocles → (∀ j, (d.segments j).rank = ρ.rank) →
      ∀ (h₀ : d.shape.size (Fin.cast h₂.symm 0) = m₀ * ρ.rank)
        (h₁ : d.shape.size (Fin.cast h₂.symm 1) = m₁ * ρ.rank),
      (∀ (w : MinimalRepresentatives d.shape
          (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos))
        (S : BlockRefinement d.shape)
        (R : BlockRefinement (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos))
        (hS : IsIntersectionRefinement (F := F.Carrier) d.shape
          (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos) w.val S)
        (hR : IsIntersectionRefinement (F := F.Carrier)
          (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos) d.shape w.val⁻¹ R)
        (hdiv : ∀ j i, ρ.rank ∣ (S j).size i),
        Nonempty (((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape
            (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos) w.val S R hS.2.1 hR.2.1).obj
            (FiniteTensor.externalSmoothObject d.blocks)).ρ.Equiv
          (FiniteTensor.externalSmoothObject (shuffleFactors T A
            (Langlands.Classification.ShuffleRefinement.refinementShuffle ρ.rank_pos d.shape h₂ h₀ h₁ w.val S hS.2.1
              w.property hdiv).val a₀ a₁)).representation)) →
        let C := BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos
        let J := Rep.of ((T.normalizedJacquetFunctor C).obj d.induced).representation
        HasCompositionSeriesLength J ((m₀ + m₁).choose m₀) ∧
          ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
            (τ : Representation ℂ (C.Levi F.Carrier) W),
            Representation.IsIrreducible τ →
              ∀ m : ℕ, HasJordanHolderMultiplicity J (Rep.of τ) m ↔
                m = Nat.card {S : Finset (Fin (m₀ + m₁)) // S.card = m₀ ∧
                  Nonempty ((FiniteTensor.externalSmoothObject
                    (shuffleFactors T A S a₀ a₁)).representation.Equiv
                      τ)} := by
  let := T.topology
  intro ρ A a₀ a₁ m₀ m₁ d h₂ hsoc hrank h₀ h₁ hpiece C J
  have hm₀ : 0 < m₀ := by
    have h := d.shape.positive (Fin.cast h₂.symm 0)
    rw [h₀] at h
    exact Nat.pos_of_mul_pos_right h
  have hn : 0 < (m₀ + m₁) * ρ.rank := Nat.mul_pos (by omega) ρ.rank_pos
  obtain ⟨S, R, hS, hR, M, e, order, s, hs⟩ :=
    Langlands.AllFieldBZ.Geometric.padicGeometricLemma.{uF, max uF uV} F T _ hn d.shape C
  let enum : Fin M ≃ MinimalRepresentatives d.shape C := order.trans e
  let evaluated := objectFiltrationAt s (FiniteTensor.externalSmoothObject d.blocks)
  have graded (i : Fin M) :
      Nonempty ((evaluated.gradedRepresentation i).ρ.Equiv
        ((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape C (enum i).val (S (enum i))
          (R (enum i)) (hS (enum i)).2.1 (hR (enum i)).2.1).obj
            (FiniteTensor.externalSmoothObject d.blocks)).ρ) := by
    have hsi := hs i
    rw [Function.comp_apply] at hsi
    obtain ⟨iso⟩ := hsi
    exact ⟨Representation.equivOfIso ((iso ≪≫ eqToIso (show _ = Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape C
      (enum i).val (S (enum i)) (R (enum i)) (hS (enum i)).2.1 (hR (enum i)).2.1 from rfl)).app
        (FiniteTensor.externalSmoothObject d.blocks))⟩
  let P : Fin M → Prop := fun i => ∀ j k, ρ.rank ∣ (S (enum i) j).size k
  have zero (i : Fin M) (hi : ¬ P i) : Subsingleton (evaluated.gradedRepresentation i) := by
    have hP := geometricPiece_subsingleton_of_not_dvd F T d hsoc ρ.rank hrank C (enum i).val
      (S (enum i)) (R (enum i)) (hS (enum i)).2.1 (hR (enum i)).2.1 hi
    obtain ⟨f⟩ := graded i
    exact @Function.Injective.subsingleton _ _ _ f.toLinearEquiv.injective hP
  obtain ⟨N, retained, t, ht⟩ :=
    ObjectRepFiltration.zeroFactorDeletionTheorem ℂ (C.Levi F.Carrier) _ M evaluated P zero
  let I := {S : Finset (Fin (m₀ + m₁)) // S.card = m₀}
  let selected : {i : Fin M // P i} ≃
      Langlands.Classification.ShuffleRefinement.DivisibleRefinementRepresentatives ρ.rank_pos d.shape S :=
    enum.subtypeEquiv (fun _ => Iff.rfl)
  let indexing : Fin N ≃ I := (retained.trans selected).trans
    (Langlands.Classification.ShuffleRefinement.divisibleEquivShuffles ρ.rank_pos d.shape h₂ h₀ h₁ S
      (fun w => (hS w).2.1))
  let family : I → Rep.{uV} ℂ (C.Levi F.Carrier) := fun S =>
    Rep.of (FiniteTensor.externalSmoothObject
      (shuffleFactors T A S.val a₀ a₁)).representation
  have hfamily : ∀ S, Representation.IsIrreducible (family S).ρ := fun S =>
    shuffleTensor_isIrreducible F T ρ.rank_pos A (m₀ + m₁) (by omega) S.val a₀ a₁
  have hgr : ∀ i, Nonempty ((t.gradedRepresentation i).ρ.Equiv (family (indexing i)).ρ) := by
    intro i
    obtain ⟨f⟩ := ht i
    obtain ⟨g⟩ := graded (retained i).val
    obtain ⟨h⟩ := hpiece (enum (retained i).val) (S _) (R _) (hS _) (hR _)
      (retained i).property
    exact ⟨(f.trans g).trans (h : _)⟩
  obtain ⟨hlen, hmult⟩ :=
    finiteFamilyFiltrationMultiplicity ℂ (C.Levi F.Carrier) I _ family hfamily N indexing t hgr
  refine ⟨?_, ?_⟩
  · rw [← card_shuffles m₀ m₁]
    exact hlen
  · intro W _ _ τ _ m
    change HasJordanHolderMultiplicity ((Langlands.AllFieldBZ.Geometric.jacquetInductionFunctor T d.shape C).obj
      (FiniteTensor.externalSmoothObject d.blocks)) (Rep.of τ) m ↔ _
    rw [hmult (Rep.of τ) m]
    apply Iff.of_eq
    congr 1
    apply Nat.card_congr
    exact Equiv.subtypeSubtypeEquivSubtypeInter
      (fun S : Finset (Fin (m₀ + m₁)) => S.card = m₀)
      (fun S => Nonempty ((FiniteTensor.externalSmoothObject
        (shuffleFactors T A S a₀ a₁)).representation.Equiv τ))

/-- Both segments of the datum have the rank of `ρ`. -/
theorem segment_rank_eq {ρ : CuspidalDatum.{uV, uF} T} {a₀ a₁ : ℝ} {n : ℕ}
    (d : T.SegmentProductDatum.{uV, uF} n) (h₂ : d.length = 2)
    (hb₀ : (d.segments ⟨0, by omega⟩).base = ρ.twist a₀)
    (hb₁ : (d.segments ⟨1, by omega⟩).base = ρ.twist a₁) :
    ∀ j, (d.segments j).rank = ρ.rank := by
  rintro ⟨j, hj⟩
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hj2 with rfl | rfl
  · have h := congrArg CuspidalDatum.rank hb₀
    exact h
  · have h := congrArg CuspidalDatum.rank hb₁
    exact h

/-- The size of block `k` of `d.shape` is the length times the rank of its segment. -/
theorem shape_size_cast {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n) (h₂ : d.length = 2)
    (k : Fin 2) :
    d.shape.size (Fin.cast h₂.symm k) =
      (d.segments ⟨k.val, by omega⟩).length * (d.segments ⟨k.val, by omega⟩).rank :=
  rfl

/-- The full Jacquet length and each irreducible multiplicity are the counts
of the shuffles supplied by the actual geometric pieces. -/
theorem twoSegmentSocleShuffleJacquet
    (h31 : SegmentFullJacquetStatement.{uF,uV} F T) :
    TwoSegmentSocleShuffleJacquetStatement.{uF,uV,uW} T := by
  intro ρ A a₀ a₁ m₀ m₁ d h₂ hA hsoc hb₀ hl₀ hb₁ hl₁
  have hrank := segment_rank_eq F T d h₂ hb₀ hb₁
  have h₀ : d.shape.size (Fin.cast h₂.symm 0) = m₀ * ρ.rank := by
    rw [shape_size_cast F T d h₂ 0]
    exact congrArg₂ (· * ·) hl₀ (hrank _)
  have h₁ : d.shape.size (Fin.cast h₂.symm 1) = m₁ * ρ.rank := by
    rw [shape_size_cast F T d h₂ 1]
    exact congrArg₂ (· * ·) hl₁ (hrank _)
  exact shuffleJacquet_of_pieces.{uF,uV,uW} F T ρ A a₀ a₁ m₀ m₁ d h₂ hsoc hrank h₀ h₁
    (fun w S R hS hR hdiv => surviving_piece_equiv F T h31 A hA a₀ a₁ d h₂ hsoc
      hb₀ hb₁ h₀ h₁ w S R hS hR hdiv)

end Langlands.AllFieldBZ.Classification.TwoSegmentShuffle
