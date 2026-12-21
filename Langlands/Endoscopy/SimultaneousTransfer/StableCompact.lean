import Langlands.Endoscopy.SimultaneousTransfer.MatrixRecovery
import Langlands.Endoscopy.SimultaneousTransfer.StableTransport
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.SplitTorusGenericWeights
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Uniform compactness for twisted conjugation on a torus slice -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped PointInstances
open StableRepresentatives

namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private theorem diagonal_embedding {k : Type u} [Field k] [IsAlgClosed k]
    [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsTorus T.toGrp)
    (j : T.toGrp ⟶ G) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
    ∃ (N : ℕ) (R : rationalPoints G →* GL (Fin N) k), IsClosedEmbedding R ∧
      ∀ z, (R (rationalPoints.map j z)).val.IsDiag := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  obtain ⟨I, _, P, wt, τ, hτ, hsurj⟩ := SplitTorusGenericWeights.exists_splitTorusDiagonal
    (T := T) (hT.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting) (ρ.restrict j)
  let R := ((MulAut.conj P⁻¹).toMonoidHom.comp ρ.rationalMatrix)
  refine ⟨N, R, ?_, ?_⟩
  · let e := (Homeomorph.mulLeft P⁻¹).trans (Homeomorph.mulRight P)
    convert e.isClosedEmbedding.comp (ρ.isClosedEmbedding_rationalMatrix hρ) using 1
    funext x
    change P⁻¹ * ρ.rationalMatrix x * (P⁻¹)⁻¹ = P⁻¹ * ρ.rationalMatrix x * P
    rw [inv_inv]
  intro z
  obtain ⟨s, rfl⟩ := hsurj z
  change (P⁻¹ * ρ.rationalMatrix (τ s ≫ j.hom.hom) * (P⁻¹)⁻¹).val.IsDiag
  rw [inv_inv, ← MatrixRepresentation.rationalMatrix_restrict]
  simp only [Units.val_mul, hτ s]
  have hPiP : (P⁻¹).val * P.val = 1 := P.inv_val
  simp only [← Matrix.mul_assoc]
  rw [hPiP, Matrix.one_mul, Matrix.mul_assoc, hPiP, Matrix.mul_one]
  exact isDiag_diagonal _

variable {F : Type u} [Field F] {J H : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J} {θ : H ≅ H}
local notation "K" => AlgebraicClosure F
local notation "JK" => baseChanged F (AlgebraicClosure F) J
local notation "HK" => baseChanged F (AlgebraicClosure F) H
local notation "up" => rationalExtend F (AlgebraicClosure F) J
local notation "down" => rationalExtend F (AlgebraicClosure F) H
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

private theorem untwist (t : rationalPoints JK) (ht : (BC).mapIso φ = (JK).innerIso t)
    (x y : rationalPoints JK) :
    (twistK φ).conj x y * t = x⁻¹ * (y * t) * x := by
  rw [twistK_conj, ← Functor.mapIso_hom, ht, comp_innerIso_hom, constantPoint_self]
  group

private theorem on_torus (p : Regular φ) (m : RegularModel φ p.val)
    (t : rationalPoints JK) (ht : (BC).mapIso φ = (JK).innerIso t)
    (q : rationalPoints J) (hq : q * p.val⁻¹ ∈ (rationalTwist φ).centralizer p.val) :
    ∃ z, rationalPoints.map ((BC).map m.i) z = up q * t := by
  apply mem_range_of_fixed m.represents
  apply (conj_eq_self_iff φ p.val _).mp
  have hf : up (q * p.val⁻¹) ∈ (twistK φ).centralizer (up p.val) := by
    change (twistK φ).conj _ _ = _
    rw [← conj_ext, show (rationalTwist φ).conj _ _ = _ from hq]
  have hp : up p.val * t ∈ (twistK φ).centralizer (up p.val) := by
    change (twistK φ).conj _ _ = _
    apply mul_right_cancel (b := t)
    rw [untwist t ht, inv_mul_cancel, one_mul]
  have hh := (twistK φ).centralizer (up p.val) |>.mul_mem hf hp
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at hh
  exact hh

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine J.X.left]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- Along the slice, a compact condition on the projected orbit of a moving point
    implies a common compact condition on the projected orbit of the center. -/
theorem compact_orbit (E : Auxiliary θ φ) (p : Regular φ) {C : Set (rationalPoints H)}
    (hc : IsCompact C) :
    ∃ D : Set (rationalPoints H), IsCompact D ∧ ∀ᶠ q in 𝓝 p.val,
      q * p.val⁻¹ ∈ (rationalTwist φ).centralizer p.val → ∀ x : rationalPoints J,
        E.project ((rationalTwist φ).conj x q) ∈ C →
        E.project ((rationalTwist φ).conj x p.val) ∈ D := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have hH := E.downstairs.isConnectedReductive.baseChange_toAlgebraicClosure
  have : IsAffineHom (HK).X.hom := hH.isAffineHom
  have : IsAffine (HK).X.left := isAffine_of_isAffineHom (HK).X.hom
  have : LocallyOfFiniteType (HK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd H.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints HK) := rationalPointTopology K (HK).X
  have := rationalPoint_isTopologicalGroup K HK
  obtain ⟨m⟩ := p.property
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }
  let T := (CommGroupScheme.baseChange (baseMap F K)).obj Z
  have hT : IsTorus T.toGrp :=
    (full_torus E.upstairs.isConnectedReductive E.innerUp m).baseChange
  let j : T.toGrp ⟶ HK := (BC).map m.i ≫ (BC).map E.π
  obtain ⟨N, R, hR, hdiag⟩ := diagonal_embedding (G := HK) (T := T) hT j
  let π := rationalPoints.map ((BC).map E.π)
  obtain ⟨t, ht⟩ := E.innerUp
  let A (y : rationalPoints H) := R (down y * π t)
  have hA : IsClosedEmbedding A := hR.comp ((Homeomorph.mulRight (π t)).isClosedEmbedding.comp
    (closed_extend (J := H) (algebraMap_isometry F K).isClosedEmbedding))
  have hem (y : rationalPoints J) : A (E.project y) = R (π (up y * t)) := by
    dsimp only [A, Auxiliary.project, π]
    simp only [GaloisPointComparison.rationalExtend_map F K E.π y, map_mul]
  have hd (y : rationalPoints J) (hy : y * p.val⁻¹ ∈ (rationalTwist φ).centralizer p.val) :
      (A (E.project y)).val.IsDiag ∧ ((A (E.project y))⁻¹).val.IsDiag := by
    obtain ⟨z, hz⟩ := on_torus p m t ht y hy
    have he : A (E.project y) = R (rationalPoints.map j z) := by
      rw [hem, ← hz]
      exact congrArg R (Category.assoc z ((BC).map m.i).hom.hom ((BC).map E.π).hom.hom)
    rw [he, ← map_inv, ← map_inv]
    exact ⟨hdiag z, hdiag z⁻¹⟩
  have hconj (x y : rationalPoints J) : A (E.project ((rationalTwist φ).conj x y)) =
      (R (π (up x)))⁻¹ * A (E.project y) * R (π (up x)) := by
    rw [hem, hem, conj_ext, untwist t ht]
    simp only [map_mul, map_inv]
  have hp := hd p.val (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  obtain ⟨D, hD, hnear⟩ := MatrixRecovery.compact_conj A hA.continuous (E.project p.val)
    hp.1 hp.2 (hc.image hA.continuous)
  have hπ : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
  refine ⟨_, hA.isCompact_preimage hD, ?_⟩
  filter_upwards [(hπ.tendsto p.val).eventually hnear] with y hy
  intro h x hx
  have hh := hd y h
  change A (E.project ((rationalTwist φ).conj x p.val)) ∈ D
  rw [hconj]
  exact hy hh.1 hh.2 _ ⟨_, hx, hconj x y⟩

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
