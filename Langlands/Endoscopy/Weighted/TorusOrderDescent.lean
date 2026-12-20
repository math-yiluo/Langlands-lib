import Langlands.Endoscopy.Weighted.CompactQuotientDescent
import Langlands.Endoscopy.Weighted.TorusClassCount

/-! # Descent of the positive subgroup normalization for local tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology Plancherel Filter _root_.Topology TopologicalSpace
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine T.X.left]

section
private local instance (A : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine A.X.left] :
    TopologicalSpace (rationalPoints A.toGrp) := rationalPointTopology F A.X

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {U : CommGroupScheme (Spec (CommRingCat.of E))}
  [IsAffine U.X.left]

/-- A closed embedding on points onto the fixed points of a continuous
endomorphism whose period divides the extension degree. -/
structure TorusFixedPoints (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (U : CommGroupScheme (Spec (CommRingCat.of E))) [IsAffine U.X.left] (n : ℕ) where
  i : rationalPoints T.toGrp →* rationalPoints U.toGrp
  closed : IsClosedEmbedding i
  σ : rationalPoints U.toGrp →* rationalPoints U.toGrp
  cont : Continuous σ
  period : ∀ y, σ^[n] y = y
  fixed : ∀ y, σ y = y ↔ ∃ x, i x = y

namespace TorusFixedPoints
open LieSumData
variable {n : ℕ} (A : TorusFixedPoints T U n)

theorem positive_comap (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (hp : ringChar 𝓀[E] = ringChar 𝓀[F]) :
    (torusPositive U hU).comap A.i = torusPositive T hT := by
  ext x
  change Tendsto (fun k : ℕ => (A.i x) ^ (ringChar 𝓀[E] ^ k)) atTop (𝓝 1) ↔
    Tendsto (fun k : ℕ => x ^ (ringChar 𝓀[F] ^ k)) atTop (𝓝 1)
  rw [A.closed.isInducing.tendsto_nhds_iff, map_one]
  simp only [Function.comp_def, map_pow, hp]

theorem compact_comap (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) :
    (rationalCommonNormKernel U.toGrp).comap A.i = rationalCommonNormKernel T.toGrp := by
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth U.toGrp.X.hom := hU.smooth
  have hK : IsCompact (rationalCommonNormKernel T.toGrp : Set (rationalPoints T.toGrp)) :=
    torusNormKernelCompactness F T.toGrp hT
  have hL : IsCompact (rationalCommonNormKernel U.toGrp : Set (rationalPoints U.toGrp)) :=
    torusNormKernelCompactness E U.toGrp hU
  refine le_antisymm
    (compactSubgroup_le_rationalCommonNormKernel _ _ (A.closed.isCompact_preimage hL)) ?_
  exact Subgroup.map_le_iff_le_comap.mp
    (compactSubgroup_le_rationalCommonNormKernel U.toGrp _ (hK.image A.closed.continuous))

/-- The orders of the compact quotients agree modulo the prime defining
the extension degree. -/
theorem compactOrder_modEq {ℓ r : ℕ} (B : TorusFixedPoints T U (ℓ ^ r))
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (hℓ : Nat.Prime ℓ)
    (hp : ringChar 𝓀[E] = ringChar 𝓀[F]) :
    compactOrder U hU ≡ compactOrder T hT [MOD ℓ] := by
  let K := rationalCommonNormKernel T.toGrp
  let L := rationalCommonNormKernel U.toGrp
  let Q := (torusPositive U hU).subgroupOf L
  have : Smooth U.toGrp.X.hom := hU.smooth
  let : IsTopologicalGroup (rationalPoints U.toGrp) := rationalPoint_isTopologicalGroup E U.toGrp
  have : T2Space (rationalPoints U.toGrp) := rationalPoint_t2Space E U.toGrp
  let : SecondCountableTopology (rationalPoints U.toGrp) :=
    rationalPoint_secondCountableTopology E U.toGrp
  have : FirstCountableTopology L :=
    firstCountableTopology_induced L (rationalPoints U.toGrp) Subtype.val
  have hL : IsCompact (L : Set (rationalPoints U.toGrp)) := torusNormKernelCompactness E U.toGrp hU
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have : Q.FiniteIndex := Subgroup.finiteIndex_iff.mpr (compactOrder_pos hU).ne'
  have hQ : PowerKernel (ringChar 𝓀[E]) Q := by
    refine ⟨(torusPositive_properties U hU).1.preimage continuous_subtype_val, fun y => ?_⟩
    rw [tendsto_subtype_rng]
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rfl
  have hi : K ≤ L.comap B.i := (B.compact_comap hT hU).ge
  have hσ : L ≤ L.comap B.σ := Subgroup.map_le_iff_le_comap.mp
    (compactSubgroup_le_rationalCommonNormKernel U.toGrp _ (hL.image B.cont))
  let i := (B.i.comp K.subtype).codRestrict L (fun x => hi x.property)
  let σ := (B.σ.comp L.subtype).codRestrict L (fun y => hσ y.property)
  apply hQ.index_modEq i _ (σ := σ) _ _ (r := r) hℓ
  · intro y
    have he : Function.Semiconj L.subtype σ B.σ := fun _ => rfl
    exact Subtype.ext (((he.iterate_right (ℓ ^ r)) y).trans (B.period _))
  · ext x
    exact SetLike.ext_iff.mp (B.positive_comap hT hU hp) x.val
  · exact (B.cont.comp continuous_subtype_val).subtype_mk _
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (B.fixed y).mp (congrArg Subtype.val hy)
      have hxK : x ∈ K := by
        rw [show K = L.comap B.i from (B.compact_comap hT hU).symm]
        exact Subgroup.mem_comap.mpr (hx.symm ▸ y.property)
      exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((B.fixed _).mpr ⟨x, rfl⟩)

end TorusFixedPoints
end
end Langlands.Endoscopy.Weighted
