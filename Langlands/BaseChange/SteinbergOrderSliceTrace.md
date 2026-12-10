# Ordinary Steinberg traces on parahoric order slices

Let \(F\) be a \(p\)-adic field with its canonical topological data and a
uniformizer \(\varpi\) defining \(\operatorname{ord}\).
Let \(K=\mathrm{GL}_{m+1}(\mathfrak o_F)\) have Haar measure one and let
\(I_B\) be the standard parahoric of block shape \(B\). For \(a\in F^\times\),
`parahoricOrderSliceTest B a` is the indicator of the determinant order
\(\operatorname{ord}(a)\) slice in the order of \(I_B\), multiplied by
\([K:I_B]\). The slice includes all elements of that determinant order in
the parahoric order.

`steinbergOrderSliceTrace` evaluates this test on the ordinary Steinberg
representation `CyclicCenteredSteinberg.steinberg`. The trace is one
when \(B=(1,\ldots,1)\) and \(\operatorname{ord}(a)\geq 0\), and zero
otherwise. `steinbergTwistOrderSliceTrace` replaces the nonzero value by
\(\chi(a)\) for an unramified determinant twist \(\chi\) with the
local constancy and admissibility witnesses for its character distribution.

The ordinary character computation uses Waldspurger's V.10 via
`steinbergSliceTrace`. The representation in that result is equivalent
to `steinberg` by `nonempty_equiv_steinberg_of_ellipticCharacter`, so its
character distribution gives the trace on the slice indicator. The
nonzero indicator trace is \(\mu(I_B)\). The finite-index Haar formula
cancels this volume against \([K:I_B]\). The twist formula uses
`distribution_twist_parahoricOrderSliceTest`, since \(\chi\) takes the
constant value \(\chi(a)\) on the determinant slice.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires: un lemme fondamental*, Canadian Journal of Mathematics 43 (4)
(1991), 852–896, §I.1 and Lemma V.10, p. 874.
