# BernsteinFiniteness

## Degreewise finite length

Fix a connected reductive group $G$ over a nonarchimedean local field
$k$. In `Langlands.Aubert.General.RationalPointFamily`, `rationalRegularExt`
specializes `SmoothRep.regularExt` to the rational point group with its
evaluation topology. The representation universe is the one used by
`aubertReps`. In each nonnegative degree this gives a contravariant functor
on the ambient category of smooth complex representations. The resolution
is taken there, before any finite-length restriction. The other regular
action supplies the output representation, as in `Homological.RegularExt`.

`RationalRegularExtFiniteLength hG` says that each such functor sends every
finite-length object to a finite-length object. The global proposition
`RationalRegularExtFiniteLengthStatement` quantifies this over $k,G$ and
the connected reductive hypothesis. This file states the assertion only.

This is the degreewise finiteness consequence of the componentwise formulation
in Bernstein, *Representations of p-adic Groups*, notes by Rumelhart, §5.1,
Theorem 31, p. 100 (`bernstein-rumelhart-1992-representations`). Finite-length
inputs can have several support sizes. For a decomposition into finitely many
components, the assertion follows by additivity from vanishing outside each
component's degree and finite length in that degree. The formulation here
isolates what is needed to restrict the output of a finite sum of Ext functors.
