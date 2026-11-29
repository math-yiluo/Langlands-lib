import Langlands.Representation.CuspidalSupport.RationalNormKernelUniformSupportProof
import Langlands.Representation.CompactCoefficient.UniformSupportFinitenessProof

/-! # Renard VI.3.4: condition (KF) on the actual norm kernel

Each compact open subgroup of the actual common rational-character norm kernel
fixes nonzero vectors in only finitely many isomorphism classes of compact
irreducible smooth complex representations of the kernel. The proof combines
the common fixed-level coefficient support `rationalNormKernelUniformSupport`
with the coefficient-space bound
`CompactCoefficientClass.fixedStratum_finite_of_uniformSupport`, using a Haar
measure on the kernel.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

/-- Condition (KF) of Renard VI.3.4 (the condition of IV.1.7) for the actual
common rational-character norm kernel: for every compact open subgroup `K` of
the kernel, the actual compact irreducible smooth complex isomorphism classes
with a nonzero `K`-fixed vector form a finite set. The field universe `uF` and
the representation-carrier universe `uV` are independent. -/
theorem rationalNormKernelFixedLevelFiniteness :
    RationalNormKernelFixedLevelFinitenessStatement.{uF, uV} := by
  intro F _ _ _ _ G hG T i hi
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  let : TopologicalSpace (GroupScheme.rationalPoints G) := rationalPointTopology F G.X
  intro _ _ _ ν hν hStandard hRoots hUnip K hK
  let H := Plancherel.rationalCommonNormKernel G
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : LocallyCompactSpace H :=
    (Plancherel.isOpen_rationalCommonNormKernel G).locallyCompactSpace
  exact CompactCoefficientClass.fixedStratum_finite_of_uniformSupport
    (Measure.haar (G := H)) K hK
    (rationalNormKernelUniformSupport.{uF, uV} F G hG T i hi ν hν hStandard hRoots hUnip K hK)

end Langlands.CuspidalSupport
