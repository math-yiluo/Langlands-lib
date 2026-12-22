# Weyl transport of regular twisted torus points

This is a geometric step towards the converse in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§2.5–2.6, pp. 124–125.
In a geometric matching pair the two transporters to the reference tori
can have different Galois discrepancies. Comparing them on a single
regular quotient coordinate should suffice to compare their actions
on the entire quotient torus.

Work on geometric points of `DiagramReference`. Let \(i:T\to G\) be
the reference inclusion and \(v:C\to G\) the map from the simply
connected derived cover of the neutral fixed group. Write \(R\) for
the given maximal torus of \(C\), \(q=\xi\) for the quotient by
\((1-\alpha)T\), and \(W\) for the actions on \(T\) realized by
normalizers of \(R\) in \(C\) via \(v\). Put \(d(a)=i(a)\dot\theta\),
using the origin of the twisted space.

`DiagramRegularWeylStatement` assumes that the reference automorphism
preserves a pinning with torus \(T\) and that there is a fixed
cocharacter whose centralizer in \(G\) is \(i(T)\). It asserts
\(v^{-1}(i(T))=R\) and that every member of \(W\) respects the fibres
of \(q\). If the full geometric centralizer of \(d(a)\) is commutative,
the statement further gives the following conclusions.

* The centralizer is contained in \(i(T)\).
* If \(g^{-1}d(a)g=d(b)\), then \(\operatorname{Int}(g)\) on \(i(T)\)
  comes from some \(w\in W\) with \(q(wb)=q(a)\).
* If \(w\in W\) and \(q(wa)=q(a)\), then \(w=1\).

The intended argument for the first equality uses that \(v(R)\)
lies in \(i(T)\) and the kernel of \(v\) is finite. For any element
of the preimage its commutator with \(R\) takes values in that kernel,
hence is trivial by connectedness. For the fibre property use that
\(v(C)\) is pointwise fixed by \(\theta\).

For the remaining assertions, \(i(T^\alpha)\) centralizes every
\(d(a)\), and its own centralizer is \(i(T)\) by the regular
cocharacter. Thus a commutative centralizer of \(d(a)\) is exactly
\(i(T^\alpha)\). The same applies to the conjugate \(d(b)\), so
\(g\) normalizes \(i(T)\). Its action commutes with \(\alpha\) by the
transporter equation. `DiagramPinnedNormalizerStatement` suggests
choosing a representative in the neutral fixed group. Lifting this
representative to \(C\) up to the connected center of the fixed group
leaves the action unchanged, since that center commutes with the regular
fixed cocharacter. The two representatives now differ by an element of
\(i(T)\), whose contribution to the transporter equation dies under
\(q\). Conversely, if \(q(wa)=q(a)\), one can adjust a fixed
representative by a torus point so that it centralizes \(d(a)\).
Containment of this centralizer in \(i(T)\) forces trivial action.
