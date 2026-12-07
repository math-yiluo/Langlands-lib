import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
import Langlands.Representation.NormalizedIntertwining.SegmentReversalRestriction

/-! Holomorphy and the image factorization for the internal reversal in the diagram. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option maxHeartbeats 600000 in
/-- A factorization of a restricted reversal by an induced quotient and inclusion,
with a fixed compact-chart map for each. -/
def HasSegmentReversalFactorization
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (w : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ) (μ : (ι → ℂ) → Fin C.length → ℂ) : Prop :=
  let T := F.canonicalTopologicalData
  let B' := permutedShape B w
  let π' := permutedBlocks (T := T) (B := B) w π
  let θ' := fun t => permutedParameter (B := B) w (θ t)
  let H := IsRestrictedPresentation (IsNormalizedPresentation.{uF, uV} F ψ ν (B := B) w π) θ
  ∃ (D : ∀ t, InducedMap T B π (θ t) J (μ t))
    (E : ∀ t, InducedMap T C J (μ t) π' (θ' t))
    (d : CompactChart T B π →ₗ[ℂ] CompactChart T C J)
    (e : CompactChart T C J →ₗ[ℂ] CompactChart T B' π'),
    (∀ t, Function.Surjective (D t)) ∧ (∀ t, Function.Injective (E t)) ∧
    (∀ t f, compactRestriction (B := C) (π := J) (s := μ t) (D t f) =
      d (compactRestriction (B := B) (π := π) (s := θ t) f)) ∧
    (∀ t f, compactRestriction (B := B') (π := π') (s := θ' t) (E t f) =
      e (compactRestriction (B := C) (π := J) (s := μ t) f)) ∧
    ∀ (L : RationalFamily (B := B) (B' := B') π π' θ θ'), H L →
      ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t)

set_option maxHeartbeats 600000 in
private theorem after_canceling_permutation
    {T : F.TopologicalData} {N : ℕ} {B : BlockShape N} {ι : Type}
    (π : Blocks.{uF, uV} T B) (θ : (ι → ℂ) → Fin B.length → ℂ)
    (w' : Equiv.Perm (Fin B.length))
    (P : ∀ D : BlockShape N, D.length = B.length → Blocks.{uF, uV} T D →
      ((ι → ℂ) → Fin D.length → ℂ) → Prop)
    (h : P B rfl π θ) :
    P (permutedShape (permutedShape B w'⁻¹) w') rfl
      (permutedBlocks (B := permutedShape B w'⁻¹) w' (permutedBlocks (B := B) w'⁻¹ π))
      (fun t => permutedParameter (B := permutedShape B w'⁻¹) w'
        (permutedParameter (B := B) w'⁻¹ (θ t))) := by
  let Q (e : Equiv.Perm (Fin B.length)) : Prop :=
    P (B.permute e) rfl (fun i => π (e i)) (fun t i => θ t (e i))
  have hw : w' * w'⁻¹ = 1 := mul_inv_cancel w'
  exact (congrArg Q hw).mpr h

variable
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T₀" => F.canonicalTopologicalData
local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T₀ k π
local notation "D₀" => segmentLocalBlocks T₀ n k π
local notation "I₀" => Fin (∑ i, (k i + 1))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1000000 in
private theorem segmentDiagram_centeredReversalFactorization
    (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} T₀ C₀)
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation)) :
    HasSegmentReversalFactorization.{uF, uV} ψ ν ρ₀ J w (segmentParameter k) id := by
  let a (i : Fin m) (j : Fin (k i + 1)) : ℂ := (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)
  have hex (i : Fin m) :
      ∃ (Q : RationalFamily (T := T₀) (B := S₀ i) (B' := permutedShape (S₀ i) Fin.revPerm)
        (D₀ i) (permutedBlocks (T := T₀) (B := S₀ i) Fin.revPerm (D₀ i))
        id (permutedParameter (B := S₀ i) Fin.revPerm)),
        IsNormalizedPresentation.{uF, uV} F ψ ν (B := S₀ i) Fin.revPerm (D₀ i) Q ∧
        Q.IsRegularAt (a i) ∧ letI := F.canonicalTopologicalData.topology
          Nonempty ((Q.value (a i)).range.toRepresentation.Equiv (J i).representation) := by
    obtain ⟨A, ⟨P, hP, hp, rfl⟩, hE⟩ := hJ i
    exact ⟨P, hP, hp, hE⟩
  choose Q hQ hq hE using hex
  exact exists_segmentReversal_restricted_factorization.{uF, uV} ψ ν n k π hπ a Q hQ hq J hE

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1600000 in
/-- After the sorting permutation, the internal reversal is regular at every
center and factors through the product of the specified local images. -/
theorem genericSegmentDiagram_reversalInputs
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : ∀ i, BlockShape (n i + 1))
    (δ : ∀ i, Blocks.{uF, max uF uV} T₀ (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (δ i j).representation)
    (hv : ∀ i j, |v i j| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (J : Blocks.{uF, max uF uV} T₀ C₀)
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation))
    (w' : Equiv.Perm I₀) (s : Fin m → ℂ) :
    let B' := permutedShape B₀ w'⁻¹
    let B₂ := permutedShape B' w'
    let π' := permutedBlocks (T := T₀) (B := B₀) w'⁻¹ ρ₀
    let ρ := permutedBlocks (T := T₀) (B := B') w' π'
    let lam := fun t => permutedParameter (B := B') w' (permutedParameter (B := B₀) w'⁻¹ (segmentParameter k t))
    IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation.{uF, uV} F ψ ν (B := B₂) w ρ) lam) s ∧
      HasSegmentReversalFactorization.{uF, uV} ψ ν ρ J w lam id := by
  let i (j : I₀) := ((segmentPosition k).symm j).1
  let S' : BlockRefinement B₀ := fun j => S (i j)
  let δ' : ∀ j, Blocks.{uF, max uF uV} T₀ (S' j) := fun j => δ (i j)
  let v' (j : I₀) : Fin (S' j).length → ℝ := v (i j)
  have hreg := isHolomorphicAt_restricted_segmentReversal_of_temperedRefinement
    hR hT ψ ν (B := B₀) k rfl ρ₀ (fun j => hπ (i j)) S' δ' v'
    (fun j l => hδ (i j) l) (fun j l => hv (i j) l) (fun j => hiso (i j)) w (fun _ => rfl) s
  have hfac := segmentDiagram_centeredReversalFactorization.{uF, uV} ψ ν n k π
    (fun i => (hπ i).2) J hJ
  let Q (B : BlockShape (∑ i, (k i + 1) * (n i + 1))) (h : B.length = (B₀).length)
      (ρ : Blocks.{uF, max uF uV} T₀ B) (lam : (Fin m → ℂ) → Fin B.length → ℂ) : Prop :=
    let σ := (finCongr h).trans ((segmentReversal k).trans (finCongr h.symm))
    IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation.{uF, uV} F ψ ν (B := B) σ ρ) lam) s ∧
      HasSegmentReversalFactorization.{uF, uV} ψ ν ρ J σ lam id
  exact after_canceling_permutation (B := B₀) ρ₀ (segmentParameter k) w' Q ⟨hreg, hfac⟩

end Langlands.NormalizedIntertwining
