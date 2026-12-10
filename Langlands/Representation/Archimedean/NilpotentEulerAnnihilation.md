# Local Euler annihilation on a nilpotent rank stratum

An infinitesimally adjoint-invariant distribution lies in the common
kernel of the infinitesimal adjoint fields. Euler differentiation
preserves this kernel because the linear adjoint fields commute with
the identity linear field. Consequently the Euler intertwining in
`NilpotentEulerChart` extends to polynomial actions.

Let \(\mathfrak g\) be the nonzero Lie algebra of a finite-dimensional
real Lie group, with nondegenerate Killing form. At an adjoint-nilpotent
point \(x\), choose an adjoint chart and a smaller product whose
closure lies inside the chart product. An infinitesimally invariant distribution with support in
the nilpotent rank bound at \(x\) becomes a distribution supported on
the zero section in this chart. On the smaller product its normal
Euler action is annihilated by the monic polynomial from
`NormalEulerAnnihilation`. The neighborhood depends on the chart and
the polynomial depends on the distribution order there.

The polynomial annihilates the ambient Euler action on that
neighborhood, and its roots are real and strictly less than
\(-\dim\mathfrak g/2\) by the normal trace bound. This is the local
calculation in Nolan R. Wallach, *Real Reductive Groups I*, §8.3.7.
