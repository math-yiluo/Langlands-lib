import Langlands.Endoscopy.TransferFactor.PinnedNormalizerCosets
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Reductive.RootDatumWeylProof

/-! # The Weyl coset of an element acting on the pinned torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The normalizer coset of a point acting on a split maximal torus over an infinite
field exists and determines the Weyl element. -/
theorem pinnedNormalizerCosets : PinnedNormalizerCosetsStatement.{u} := by
  intro K _ _ G _ p n hn
  let : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  constructor
  · intro g τ hg
    have hg' : IsNormalizingPoint p.inclusion g τ := by
      let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      apply Grp.hom_ext
      apply p.isSplitTorus.hom_ext_kpoints
      intro t
      rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
        constantPoint_self, ← Category.assoc]
      exact hg t
    let m : normalizerPoints p.inclusion := ⟨g, τ, hg'⟩
    have hm : weylAction p.inclusion m ∈ weylImage p.inclusion := ⟨m, rfl⟩
    rw [(weylGroup K G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
      p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1] at hm
    obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp hm
    let u : p.rootDatum.weylGroup := ⟨w, hw⟩
    have he' : weylAction p.inclusion (n u) = weylAction p.inclusion m := (hn u).trans he
    have hc : (n u).val⁻¹ * g ∈ (torusCentralizer p.inclusion).carrier (Over.mk (𝟙 _)) := by
      rw [torusCentralizer_carrier_base]
      apply (p.isSplitTorus.weylAction_eq_one_iff p.inclusion ((n u)⁻¹ * m)).mp
      rw [map_mul, map_inv, he', inv_mul_cancel]
    rw [maximalTorusCentralizer K G p.isConnectedReductive p.torus p.inclusion
      p.isMaximalTorus, SubgroupFunctor.mem_range] at hc
    obtain ⟨t, ht⟩ := hc
    exact ⟨u, t, (inv_mul_eq_iff_eq_mul.mp ht.symm)⟩
  · intro u v t t' he
    have ht (x : rationalPoints p.torus.toGrp) :
        weylAction p.inclusion (p.torusPointsToNormalizer x) = 1 := by
      apply (p.isSplitTorus.weylAction_eq_one_iff p.inclusion _).mpr
      rw [← torusCentralizer_carrier_base]
      exact range_le_torusCentralizer p.inclusion _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
    have hnm : n u * p.torusPointsToNormalizer t = n v * p.torusPointsToNormalizer t' :=
      Subtype.ext he
    have h := congrArg (weylAction p.inclusion) hnm
    rw [map_mul, map_mul, ht, ht, mul_one, mul_one, hn, hn] at h
    exact Subtype.ext (RootPairing.Equiv.weightHom_injective p.rootDatum h)

end Langlands.Endoscopy.TransferFactor
