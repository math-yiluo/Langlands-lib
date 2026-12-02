# Integral split charts at almost all finite places

The theorem `eventually_integralSplitCharts` identifies the lattice of any fixed basis
of a central simple algebra over a number field with the full integral matrix order at
almost every finite place. The statement preserves independent universes for the center
and algebra.

The basis coordinates realize the algebra in the universe of its center. The finite-support
theorem `Brauer.finite_nonsplitFinitePlaces` applies to the transported algebra. Transporting
the local charts back and comparing dimensions gives matrix size equal to the original degree.

The multiplication coefficients and the coordinates of the regular-trace dual basis are two
finite families of number field elements, so they are simultaneously integral outside a finite
set of places. At each remaining place `integralSplitChart_mem_iff` identifies the completed
basis lattice with the matrix order. This gives the split order used for condition (a) of
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), pp. 655–656.
