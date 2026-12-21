# Transition functions from graphs on a double overlap

The input to `exists_transition` is a map $p:U\to X$ whose double
overlap is the coproduct of graphs of endomorphisms $a_i$ of $U$.
A monomorphism $q:X\to Y$ allows the result to be used over $Y$,
since two maps into $U$ equalized by $qp$ are equalized by $p$.
The application takes $q$ to be the change of presentation of a ring
of integers. The labels $r_i$ in a group satisfy
$r_{m(i,j)}=r_i r_j$ when $a_{m(i,j)}=a_j\circ a_i$.

Assign $r_i$ on the image of the $i$th summand. The images cover,
are disjoint and open, so this function is locally constant. Pull it
back along the comparison of the two overlaps. If the second map is
the first followed by $a_i$, the universal property of the pullback
shows the value is $r_i$.

To prove the cocycle law on any test scheme, restrict three maps to the
spectrum of the residue field at each point. Each consecutive pair
factors through one graph because the graph is open and the source has
one point. The outer pair therefore lies on the graph indexed by
$m(i,j)$. Multiplicativity proves the law pointwise, giving the
`Transition` used by the discrete torsor construction.
