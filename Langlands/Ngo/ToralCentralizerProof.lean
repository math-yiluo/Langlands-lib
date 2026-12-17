import Langlands.Ngo.ToralStabilizerNormalizer
import Langlands.Ngo.ToralStabilizerWeyl
import Langlands.Ngo.ToralWeylFreeProof

/-! # The centralizer of a regular toral tangent vector -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

open ToralStabilizer

/-- Reduction of the full stabilizer calculation to freeness on the regular locus. -/
theorem toralCentralizer_of_weylFree (hw : ToralWeylFreeStatement.{u,u,u,u}) :
    ToralCentralizerStatement.{u} := by
  intro k _ G _ p hc A _ _ ξ x hx hu g hg
  have hn := normalizes p hx hu hg
  have hz : g ∈ (torusCentralizer p.inclusion).carrier
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) := by
    apply centralizes_of_fields p hn
    intro K _ _ f
    have hx' := tangent_map p hx f
    have hg' := fixed_map p hg f
    exact centralizes_of_constant p (normalizes p hx' (hu.map f) hg') hg'
      (constant_centralizes p hw hc hx' (hu.map f))
  rwa [maximalTorusCentralizer k G p.isConnectedReductive _ _ p.isMaximalTorus,
    SubgroupFunctor.mem_range] at hz

/-- The full stabilizer is contained in the split torus on every affine test. -/
theorem toralCentralizer : ToralCentralizerStatement.{u} :=
  toralCentralizer_of_weylFree toralWeylFree

end Langlands.Ngo
