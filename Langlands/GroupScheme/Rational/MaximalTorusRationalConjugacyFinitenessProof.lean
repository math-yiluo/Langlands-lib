import Langlands.LocalField.FiniteGaloisCocyclesProof
import Langlands.GroupScheme.Rational.MaximalTorusRationalConjugacyFinitenessStatement
import Langlands.GroupScheme.Rational.RealizedTorusWeylCocycles
import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentProof
import Langlands.GroupScheme.Rational.MaximalTorusWeylFibreProof
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # Finiteness of rational conjugacy classes of maximal tori -/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section Realized

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)

/-- All realized projections form a finite set of functions over a local field
of characteristic zero. -/
theorem finite_realizedTorusWeylCocycles [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsAlgClosure F K]
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i) :
    (realizedTorusWeylCocycles F K i).Finite := by
  let := hG.smooth
  let := hG.isAffineHom
  let := finite_geometricWeylGroup F K i hG hi
  exact (Langlands.LocalField.finiteGaloisCocycles F K _ (torusWeylGaloisAction F K i)
    (torusWeylGaloisAction_finite_fixing F K i)).subset
    (realizedTorusWeylCocycles_subset F K i)

end Realized

/-- Renard, V.2.1, finiteness for all maximal tori defined over the ground field. -/
theorem maximalTorusRationalConjugacyFiniteness :
    MaximalTorusRationalConjugacyFinitenessStatement.{u} := by
  intro F _ _ _ _ _ G hG
  let := hG.smooth
  let := hG.isAffineHom
  obtain ⟨T, i, hi⟩ := maximalTorusExistence F G
  let K := AlgebraicClosure F
  refine hasFiniteMaximalTorusConjugacyClasses_of_weyl_fibres F K i
    (finite_realizedTorusWeylCocycles F K i hG hi) ?_ ?_
  · intro S j hj
    exact (maximalTorusTransporterDescent F K G hG T S i j hi hj).1
  · intro S₀ j₀ hj₀ h e₀ he
    exact maximalTorusWeylFibre_local F K G hG T S₀ i j₀ hi hj₀ h e₀ he

end Langlands.GroupScheme
