# The lisse lift of the arithmetic specialization quotient

The functor `originShiftedGenericCone` restricts a bounded constructible complex
on the affine line to the arithmetic henselian trait at zero. It takes the
generic restriction of the cone of the structural adjunction counit, then
shifts by $[-1]$. This is the generic vertex of the shifted specialization
triangle used in Laumon (1987), §2.3.2, pp. 159–160.

The theorem `exists_originSpecializationLisseLift` assumes
`CurvePerverseOriginGenericConeStatement`. For a functor with perverse values on
the line, this hypothesis puts every value of the shifted generic cone in the
essential image of the fully faithful degree-zero embedding of lisse sheaves.
The essential-image lift gives a lisse-valued functor and a natural isomorphism
from its degree-zero complexes to the shifted generic cone.

The restriction of derived sections to the closed fibre of the arithmetic
trait is invertible. Open–closed localization therefore identifies the
specialization cone naturally with the extension by zero of its generic
restriction. After shifting the counit triangle, the second arrow, including
the shift sign, gives the natural arrow to the extension by zero of the lisse
lift. The first vertex has the form $Lb^*P$ because the derived pullback along
the structure map $b$ commutes with shifts. Transport along the first- and
third-vertex isomorphisms gives the distinguished triangle asserted in the
theorem.
