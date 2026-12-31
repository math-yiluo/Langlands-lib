# From the two index bounds to the directed alcove index

`Chart.Realizes.alcoveFixer_relIndex_of_bounds` is a conditional comparison
of the full pointwise alcove fixers at two regular positions \(p,q\) with
the depth-zero Lie lattices. The hypotheses `FixerStepBoundStatement` and
`CocharacterIndexBoundStatement` are the two group bounds of
`FacetIndexBounds`.

Write \(K_x,I_x,L_x\) for the point fixer, alcove fixer and depth-zero
lattice. Starting a short distance behind \(p\) in its own alcove gives
the incoming point required by `fixer_relIndex_bound`. Thus imposing
\(K_z\) on \(I_p\) costs at most \([L_p:L_p\cap L_z]\) for any position
\(z\). On a segment in one alcove the lattice bound is one. In particular,
fixing a position and a point behind it forces fixation all the way along
such a segment.

To pass to \(I_q\), the argument `whole_alcove` uses a rational point
fixing \(q\) and short segments in every direction at a position \(x\).
Take \(v=q+s(x-q)\) in the alcove of \(q\) with \(0<s\le 1\). For another
point \(z\) there, choose \(r>0\) so \(x+r(v-z)\) is fixed. Convexity of
the fixed set gives fixation of \(v\) and \(v+sr(v-z)\). The preceding
index-one argument then gives fixation of \(z\). Taking \(x=p\) gives
the upper bound for \(I_q\) on \(I_p\).

For the reverse inequality extend to \(z=p+m(q-p)\), where \(m\) is a
positive integer making the displacement integral and invariant on roots.
Apply the cocharacter bound with \(J=I_p\). Conjugating back by the
resulting element, a point of \(K_z\cap I_p\) fixes \(p\) and short
segments in all directions at \(p+(p-z)\). By `whole_alcove` it fixes
the alcove at \(p\). Thus the lower bound applies already to the index
of imposing \(K_z\) on \(I_p\). The triangle inequality for relative
indices through \(I_q\), followed by the upper bound from \(q\) to \(z\),
gives
\[
[L_p:L_p\cap L_z]\le [L_q:L_q\cap L_z]\,[I_p:I_p\cap I_q].
\]
The left side factors through \(L_q\). The common factor is positive
because it bounds a finite group index from above, so it cancels.
