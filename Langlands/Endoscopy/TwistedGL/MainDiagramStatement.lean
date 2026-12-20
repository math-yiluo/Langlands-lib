import Langlands.Endoscopy.TwistedGL.MatchedRowsStatement
import Langlands.Endoscopy.TwistedGL.RowImageIdentificationStatement
import Langlands.Endoscopy.TwistedGL.StringProjection

/-! # The main twisted GL diagram on the projection of the standard module -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 900000 in
/-- The three factors of the twisted operator. The block equivalences are
supplied on the target order of the normalized operator. -/
def IsTwistedValue (D : BlockShape n) (π' π : Blocks.{u,max u v} 𝕋 D)
    (s : Fin D.length → ℂ) (w : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences 𝕋 D π' π)
    (U : induced 𝕋 D π s ≃ₗ[ℂ] induced 𝕋 D π s) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ (P : PinnedPullback F c hc hcont D π s)
    (R : InducedMap 𝕋 D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter s) π' s),
    IsNormalizedTo.{u,v} F ψ ν (B := D.reverse) w R ∧
    ∀ f, U f = induceBlocks 𝕋 D π' π e s (R (P.equiv.toLinearEquiv f))

set_option maxHeartbeats 1400000 in
/-- Equality on every section, with existence and uniqueness of both horizontal
operators and their covariance for the pinned action. -/
def ComparesProjection (B D : BlockShape n) (J' J : Blocks.{u,max u v} 𝕋 B)
    (π' π : Blocks.{u,max u v} 𝕋 D) (s : Fin D.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (w : Equiv.Perm (Fin D.length))
    (b : BlockEquivalences 𝕋 B J' J) (e : BlockEquivalences 𝕋 D π' π)
    (d : InducedMap 𝕋 D π s J 0) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let H := IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π s w e
  let L := IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b
  let I := (induced 𝕋 D π s).representation
  let Y := (induced 𝕋 B J 0).representation
  (∃! U, H U) ∧ (∃! V, L V) ∧ ∀ U V, H U → L V →
    (∀ g f, U (I g f) = I (glTwist c n hc g) (U f)) ∧
    (∀ g x, V (Y g x) = Y (glTwist c n hc g) (V x)) ∧
    ∀ f, d (U f) = V (d f)

variable (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (q' : RowMaps F B S δ' v₀ J') (q : RowMaps F B S δ v₀ J)
    (e : ∀ i, BlockEquivalences F.canonicalTopologicalData (S i) (δ' i) (δ i))

/-- The map on the inducing quotients is obtained by descent of the maps on
the individual standard modules, in their complex induction realizations. -/
def IsRowDescent (b : BlockEquivalences 𝕋 B J' J) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ i, let t := fun j => (v₀ i j : ℂ)
       ∀ f : induced 𝕋 (S i) (δ' i) t,
         (b i).toLinearEquiv (q' i ((yEquiv 𝕋 (S i) (δ' i) (v₀ i)).symm.toLinearEquiv f)) =
           q i ((yEquiv 𝕋 (S i) (δ i) (v₀ i)).symm.toLinearEquiv
             (induceBlocks 𝕋 (S i) (δ' i) (δ i) (e i) t f))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
/-- The two Weyl permutations and the common inducing maps in the diagram. -/
def TwistedDiagram (σ : Equiv.Perm (Fin B.length))
    (ρ r : Equiv.Perm (Fin (B.flatten S).length))
    (d : InducedMap 𝕋 (permutedShape (B.flatten S) r⁻¹)
      (permutedBlocks r⁻¹ (firstBlocks F B S δ))
      (permutedParameter r⁻¹ (firstParameter B S v₀)) J 0) : Prop :=
  let π' := firstBlocks F B S δ'
  let π := firstBlocks F B S δ
  let E := permutedShape (B.flatten S) r⁻¹
  let a := firstEquivalences.{u,v} F B S δ' δ e
  let a₂ := reorderedEquivalences 𝕋 (B.flatten S) π' π a r
  let H := IsRowDescent.{u,v} F B S δ' δ v₀ J' J q' q e
  (∃! b, H b) ∧ ∀ b, H b →
    ComparesProjection.{u,v,z} F c hc hcont ψ ν B E J' J
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (permutedParameter (B := B.flatten S) r⁻¹ (firstParameter B S v₀))
      σ (r⁻¹ * ρ * thetaWeyl r) b a₂ d

end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
/-- Theorem 3.4.2 for the ordered strings, with any common family of
identifications of the corresponding tempered blocks. -/
def MainDiagramStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ {B : BlockShape n} (A : Strings B) (τ : A.Series.{u,v} F)
    (σ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    (∀ x, ψ (c x) = ψ x) → A.DiscreteSeries F τ → A.Matches σ →
    let δ := A.weightBlocks F τ
    let v₀ := A.rowWeights
    let r := A.secondOrder
    let L := RegularRows F B A.rows δ (rowReversals B A.rows) v₀ ψ ν
    let M := IsReorderingValue.{u,v} F (B.flatten A.rows) (firstBlocks F B A.rows δ)
      (firstParameter B A.rows v₀) r ψ ν
    (∃ Q, L Q) ∧ (∃! R, M R) ∧
    ∃ ρ : Equiv.Perm (Fin A.first.length),
      HEq (refinedPermutation B.reverse A.thetaRows σ) ρ ∧
      A.wPrime σ = A.second.reverse.blockPermutation (r⁻¹ * ρ * thetaWeyl r)⁻¹ ∧
      ∀ (Q : RowFamilies F B A.rows δ (rowReversals B A.rows))
        (R : ReorderingMap.{u,v} F (B.flatten A.rows) (firstBlocks F B A.rows δ)
          (firstParameter B A.rows v₀) r), L Q → M R →
      let J := rowImages.{u,v} F B A.rows δ v₀ Q
      let q := imageRowMaps.{u,v} F B A.rows δ v₀ Q
      let d := langlandsProjection.{u,v} F B A.rows δ v₀ Q r R
      let H := IsMatchedRows.{u,v,z} F c hc hcont B A.rows δ v₀ J σ q
      IsStandardProjection d ∧ (∃ δ' J' q', H δ' J' q') ∧
      ∀ δ' J' q', H δ' J' q' →
        ∀ e, TwistedDiagram.{u,v,z} F c hc hcont ψ ν B A.rows δ' δ v₀ J' J q' q e σ ρ r d

end Langlands.Endoscopy.TwistedGL
