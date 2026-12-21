# The unitary action over a local field

Let $F$ be a nonarchimedean local field of characteristic zero and let
$E=F(\sqrt a)$ for a nonsquare $a\in F^\times$. Use the spectral norm
on $E$. `UnitaryActionStatement` asserts that the quasi-split unitary
matrix group of size $n$ is locally compact and second countable and
that every Borel Haar measure on it is right invariant.

The Lie algebra has its $F$-module topology as a subspace of the
matrices over $E$. The action `unitaryAdjoint` is jointly continuous
and commutes with multiplication by $F$-scalars. These are inputs to the
rational orbital measure calculation for AGIKMS D.1.2 and D.3.
