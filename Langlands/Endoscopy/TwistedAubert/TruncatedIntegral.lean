import Langlands.Endoscopy.TwistedAubert.FlatTruncation
import Langlands.Endoscopy.TwistedAubert.IntegralLimit
import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.RefinementInversionCoordinates
import Langlands.Representation.NormalizedIntertwining.UnnormalizedBridge
import Langlands.Representation.Classification.SegmentFullJacquetAssembly
import Langlands.BaseChange.TwistedVanDijk.Groups

/-! # Coordinate integrals of flat truncations -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Induction Filter MeasureTheory
open scoped Classical _root_.Topology
open CuspidalSupport

universe u v
variable {n : ℕ} {B C : BlockShape n} {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
local notation "𝕋" => E.canonicalTopologicalData
local notation "G" => GeneralLinear n E.Carrier
local instance truncIntTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology

/-- Stable sorting inverts matrix positions only between distinct rows. -/
theorem RowAssignment.inversion_mem_radical (x : RowAssignment B C)
    (t : InversionCoordinates B x.order → E.Carrier) :
    inversionRadical B x.order t ∈ C.unipotentSubgroup E.Carrier := by
  have hn (i j : Fin n) (h : blockIndex C j ≤ blockIndex C i) :
      (i,j) ∉ permutationInversions n (B.blockPermutation x.order⁻¹).symm := by
    rw [← x.cell_permutation]
    intro hij
    obtain ⟨hlt,hinv⟩ := (mem_permutationInversions_iff _ _ _).mp hij
    exact hinv.not_ge ((strictMono_index_iff C _).mp x.cell.val.property.2 i j
      (le_antisymm (blockIndex_monotone C hlt.le) h) hlt).le
  rw [mem_unipotent_iff_blockIndex,mem_parabolic_iff_blockIndex]
  constructor
  · intro i j h
    have hij : i ≠ j := fun e => h.ne (congrArg (blockIndex C) e.symm)
    rw [inversionRadical_apply,ite_eq_right hij,dite_eq_right (hn i j h.le)]
  · intro i j h
    rw [inversionRadical_apply,dite_eq_right (hn i j h.ge)]

namespace GLComplex.Columns
open Aubert.ActualCutComplex
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)
local instance truncIntTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n

set_option maxHeartbeats 1600000

/-- The correction for the Tits lift is a single invertible scalar, independent
of the inducing parameter and of the point of evaluation. -/
theorem tits_factor (x : RowAssignment L.shape C) :
    ∃ d : ℂˣ, ∀ (s : Fin L.shape.length → ℂ) (f : NormalizedIntertwining.induced 𝕋 L.shape L.blocks s) (g : G),
      inducedEval f ((weylRepresentative L.shape x.order)⁻¹ * g) =
        (d : ℂ) • inducedEval f ((permutation n E.Carrier x.cell.val.val)⁻¹ * g) := by
  let B := L.shape
  let w := B.blockPermutation x.order⁻¹
  let t : Fin B.length → E.Carrierˣ := fun i =>
    (-1) ^ titsExponent w (B.index i ⟨0,B.positive i⟩)
  let m := B.blockScalarLevi E.Carrier t
  have he : B.leviEmbedding E.Carrier m = (titsSign E w)⁻¹ := by
    change B.blockScalar E.Carrier t = _
    apply Units.ext
    rw [B.coe_blockScalar]
    change Matrix.diagonal _ = Matrix.diagonal (fun j => (-1 : E.Carrier) ^ titsExponent w j)
    congr 1
    funext j
    change ((t (blockIndex B j)) : E.Carrier) = _
    simp only [t,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
    rw [Unnormalized.titsExponent_eq_of_blockIndex_eq B x.order
      (x := B.index (blockIndex B j) ⟨0,B.positive _⟩) (y := j) (blockIndex_index _ _ _)]
  have hm : m ∈ maximalCompactLevi 𝕋 B := by
    let := (𝕋).valuativeRel
    let := (𝕋).localField
    have hm' : B.leviEmbedding E.Carrier m ∈ maximalCompact 𝕋 n := by
      rw [he]
      exact (maximalCompact 𝕋 n).inv_mem (Unnormalized.titsSign_mem_compactOpen E w)
    exact fun i _ => (BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff B m).mp hm' i
  choose ω hω using fun i => SegmentFullJacquet.exists_hasScalarCharacter E 𝕋 (L.A i)
  refine ⟨∏ i, ω i (t i), fun s f g => ?_⟩
  rw [x.cell_permutation,weylRepresentative,titsLift,mul_inv_rev,← he,mul_assoc,
    inducedEval_compactLevi_mul 𝕋 f ⟨m,hm⟩]
  have hu : ((∏ i, ω i (t i) : ℂˣ) : ℂ) = ∏ i, (ω i (t i) : ℂ) :=
    map_prod (Units.coeHom ℂ) _ _
  rw [hu]
  exact SegmentFullJacquet.blockTensor_blockScalarLevi (B := B)
    (σ := fun i => (L.blocks i).representation) hω t _

open CompactVariation
variable (x : RowAssignment L.shape C) {z : ℂ} [MeasurableSpace E.Carrier] [BorelSpace E.Carrier]
    {μ : Measure E.Carrier}
    {A : InducedMap E.canonicalTopologicalData L.shape L.blocks (z • x.direction) (permutedBlocks x.order L.blocks)
      (permutedParameter x.order (z • x.direction))}
local notation "R" => blockTensorRepresentation E.canonicalTopologicalData L.shape L.blocks
local notation "U" => InversionCoordinates L.shape x.order
local notation "W" => permutation n E.Carrier x.cell.val.val

/-- The orbital integrand in inversion coordinates, based at the plain permutation. -/
def orbitIntegrand (a : Y.A) (k : G) (t : U → E.Carrier) : BlockTensor 𝕋 L.shape L.blocks :=
  L.value a ((W)⁻¹ * inversionRadical L.shape x.order t * k)

/-- With the plain permutation in the integrand the output is corrected by a
single scalar for all sections and compact evaluation points. -/
theorem plain_integral (hA : IsIntertwiningIntegral μ x.order L.blocks (z • x.direction) A) :
    ∃ d : ℂˣ, ∀ (a : Y.A) (k : G), k ∈ maximalCompact 𝕋 n →
      SmoothWeakIntegral.HasIntegral R (Measure.pi fun _ : U => μ)
        (fun t => inducedEval (extendParameter (L.zeroChart a) (z • x.direction))
          ((W)⁻¹ * inversionRadical L.shape x.order t * k))
        ((d : ℂ) • (PiTensorProduct.reindex ℂ (fun j => (L.blocks j : Type (max u v)))
          x.order).symm (inducedEval (fixedMap A (L.zeroChart a)) k)) := by
  obtain ⟨d,hd⟩ := L.tits_factor x
  refine ⟨d⁻¹,fun a k hk => ?_⟩
  let f := extendParameter (L.zeroChart a) (z • x.direction)
  have ha := (isIntertwiningIntegral_iff_coordinates 𝕋 x.order μ A).mp hA f k
  have he : inducedEval (fixedMap A (L.zeroChart a)) k = inducedEval (A f) k := by
    change inducedEval (extendParameter (A f) 0) k = _
    rw [inducedEval_extendParameter,iwasawaTwist_of_mem _ hk,Units.val_one,one_smul]
  rw [he]
  have h := ha.smul ((d⁻¹ : ℂˣ) : ℂ)
  have eq : ((d⁻¹ : ℂˣ) : ℂ) • (fun t : U → E.Carrier =>
      inducedEval f ((weylRepresentative L.shape x.order)⁻¹ * inversionRadical L.shape x.order t * k)) =
      (fun t => inducedEval f ((W)⁻¹ * inversionRadical L.shape x.order t * k)) := by
    funext t
    rw [Pi.smul_apply,mul_assoc,hd,smul_smul,Units.inv_mul,one_smul,mul_assoc]
  rw [eq] at h
  exact h

omit [BorelSpace E.Carrier] in
/-- Convergence of the truncated orbital evaluations against a smooth dual
functional. The truncations and the limit may be given by any representing
vectors for their weak integrals. -/
theorem tendsto_flat {a : Y.A} {y : ℕ → Y.A} (hy : L.FlatTruncation x z a y)
    {k : G} (hk : k ∈ C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n)
    {a' : BlockTensor 𝕋 L.shape L.blocks} {y' : ℕ → BlockTensor 𝕋 L.shape L.blocks}
    (ha' : SmoothWeakIntegral.HasIntegral R (Measure.pi fun _ : U => μ)
      (fun t => inducedEval (extendParameter (L.zeroChart a) (z • x.direction))
        ((W)⁻¹ * inversionRadical L.shape x.order t * k)) a')
    (hy' : ∀ j, SmoothWeakIntegral.HasIntegral R (Measure.pi fun _ : U => μ)
      (L.orbitIntegrand x (y j) k) (y' j))
    (ℓ : SmoothDual R) : Tendsto (fun j => ℓ.val (y' j)) atTop (𝓝 (ℓ.val a')) := by
  refine tendsto_cutoff_integral _ _ _ _ (ha' ℓ).1 (ha' ℓ).2
    (fun j => (hy' j ℓ).1.aestronglyMeasurable) (fun j => (hy' j ℓ).2) ?_ ?_
  · intro j t
    rcases (hy _ (x.inversion_mem_radical t)).2 j with h | h
    · exact Or.inl (congrArg ℓ.val (h k hk))
    · exact Or.inr ((congrArg ℓ.val (h k hk)).trans (map_zero ℓ.val))
  · intro t
    exact (hy _ (x.inversion_mem_radical t)).1.mono fun _ h => congrArg ℓ.val (h k hk)

omit [MeasurableSpace E.Carrier] [BorelSpace E.Carrier] in
/-- Right invariance on the compact row subgroup holds for every truncation
with the very same stabilizer as for the original compact section. -/
theorem flat_invariant {a : Y.A} {y : ℕ → Y.A} (hy : L.FlatTruncation x z a y)
    {k h : G} (hk : k ∈ C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n)
    (hh : h ∈ C.parabolic E.Carrier) (hs : h ∈ rightStabilizer (L.zeroChart a))
    (j : ℕ) (t : U → E.Carrier) :
    L.orbitIntegrand x (y j) (k * h) t = L.orbitIntegrand x (y j) k t := by
  have hkh : k * h ∈ C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n :=
    Subgroup.mul_mem _ hk ⟨hh,rightStabilizer_le _ hs⟩
  rcases (hy _ (x.inversion_mem_radical t)).2 j with he | he
  · exact (he _ hkh).trans ((by rw [← mul_assoc,inducedEval_extendParameter_mul _ _ hs] :
      inducedEval (extendParameter (L.zeroChart a) (z • x.direction))
        ((W)⁻¹ * inversionRadical L.shape x.order t * (k * h)) =
      inducedEval (extendParameter (L.zeroChart a) (z • x.direction))
        ((W)⁻¹ * inversionRadical L.shape x.order t * k)).trans (he _ hk).symm)
  · exact (he _ hkh).trans (he _ hk).symm

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
