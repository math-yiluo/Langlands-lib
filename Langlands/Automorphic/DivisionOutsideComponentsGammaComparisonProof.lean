import Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonReduction
import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonProof

/-! # Comparison of the products of local gamma factors on the exceptional places

For two irreducible summands of `L²([G'])` of a division unit group with the same
components outside a finite set `Ω` of finite places, and nonzero local gamma factors
of both at the places of `Ω` (`IsMemberGammaFactor`), the products over `Ω` of the gamma
factors at `q_w^(-t)` agree up to a nonzero constant for all sufficiently large real
`t`. For the unit group of a division algebra, this is the comparison obtained by
dividing the global functional equations in the proof of Deligne–Kazhdan–Vignéras,
B.1.e (printed p. 81).

The reduction `divisionOutsideComponentsGammaComparisonReduction` derives this from the
comparison of the products of local zeta quotients on `Ω`, which
`divisionOutsideComponentsZetaComparison` proves.
-/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- The products over `Ω` of the local gamma factors of two summands of `L²([G'])` with the
same components outside `Ω` (`IsOutsideComponentsMember`) agree up to a nonzero constant for
all large real `t`: `DivisionOutsideComponentsGammaComparisonStatement`. -/
theorem divisionOutsideComponentsGammaComparison :
    DivisionOutsideComponentsGammaComparisonStatement :=
  divisionOutsideComponentsGammaComparisonReduction divisionOutsideComponentsZetaComparison

end Langlands.Automorphic.DivisionHeckeClass
