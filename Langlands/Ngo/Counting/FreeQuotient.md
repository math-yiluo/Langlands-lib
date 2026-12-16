# Twisted points under a free quotient

Let \(q:P\to Q\) be a surjective group homomorphism and
\(\pi:M\to N\) a surjection of sets, with \(\pi(hm)=q(h)\pi(m)\).
Suppose both maps intertwine the respective Frobenius automorphisms
and the kernel of \(q\) acts simply transitively on each fibre of
\(\pi\). The Frobenius maps here may be any automorphisms compatible
with the actions.

`Langlands.Ngo.Counting.FreeQuotientStatement` asserts an equivalence
of twisted groupoids given by
\[
        (m,p)\longmapsto(\pi(m),q(p)),\qquad h\longmapsto q(h).
\]
If the target groupoid has finitely many isomorphism classes and finite
automorphism groups, so does the source. For an invariant character
\(\chi\) of \(Q\) with values in the units of a characteristic zero
field, the weighted cardinality upstairs with \(\chi\circ q\) equals
that downstairs with \(\chi\).

The source is the comparison with
\([(M/\Lambda)/(P/\Lambda)]\) in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§8.1.9–12, pp. 138–140. The statement isolates the
argument on geometric points. For a lift \(m\) of a point downstairs,
one can adjust a lift of the twist by a unique kernel element so that
\(p\tau(m)=m\). The same adjustment gives a unique lift of an arrow
between specified objects. This explains why the comparison includes
automorphisms and leaves their denominators unchanged. The file gives
the statement only. It makes no assertion of representability of
lattice quotients or of descent for their cohomology.
