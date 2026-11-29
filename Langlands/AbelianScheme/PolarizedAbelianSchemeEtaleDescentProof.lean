import Langlands.AbelianScheme.PolarizedEtaleDescent.GroupSolution
import Langlands.AbelianScheme.PolarizedEtaleDescent.PolarizationDescent
import Langlands.AbelianScheme.AbelianOfEtaleBaseChange
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness

/-! # Effective étale descent of a polarized abelian scheme: proof -/

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open PolarizedFiniteLevel PolarizedEtaleDescent GroupScheme.Descent

/-- Over a locally noetherian base, a polarized abelian scheme with a polarization-preserving
Čech datum along a surjective étale morphism comes from a polarized abelian scheme over the
base. -/
theorem polarizedAbelianSchemeEtaleDescent : PolarizedAbelianSchemeEtaleDescentStatement.{u} := by
  intro P B U _ p _ _ A D W lam hlam hcompat
  let s := groupSolution D hlam hcompat
  let A₀ := ofEtaleBaseChange p s.obj s.iso
  let e : (baseChange p).obj A₀ ≅ A := ofEtaleBaseChangeIso p s.obj s.iso
  have he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom) := s.compatible
  let V := DualWitness.ofQuasiSeparated A₀
  exact ⟨A₀, V, descendedMap e V he hcompat, e, isPolarization_descendedMap e V hlam he hcompat,
    he, pullbackMap_descendedMap e V he hcompat⟩

end Langlands.AbelianScheme
