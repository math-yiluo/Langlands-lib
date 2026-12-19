# From Frobenius to the arithmetic action on Picard components

`Langlands.Ngo.Local.picardComponentAction` proves
[`PicardComponentActionStatement`](PicardComponentAction.md). The two
actions of \(\Gamma/I\) are determined by the action on \(M\). The key
point is to show that each \(\rho(\gamma)\) respects the fibres of the
two projections, even though the hypotheses give formulas only for
inertia and a single lift \(F\) of Frobenius.

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, (3.9.1) and
Lemmas 3.9.3–4, pp. 50–51, the cocharacter lattice maps through its
inertia coinvariants to the Picard component group for the neutral
model, then onto the one for the full model. The proof of Proposition
8.2.7, (8.2.8)–(8.2.9), p. 147, uses Frobenius on the local Picard
sequence. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The group argument here takes the Frobenius formulas of
[`PicardComponentNaturalityStatement`](PicardComponentNaturality.md)
as hypotheses.

## Descent along one projection

Let \(p(m)=d(\operatorname{ofAdd} m)\). In `descend_orbit`, suppose
\(p(m)=p(n)\). Consider the locally constant functions
\[
  \gamma\longmapsto p(\rho(\gamma)m),\qquad
  \gamma\longmapsto p(\rho(\gamma)n).
\]
They agree on \(I\) by inertia invariance. Replacing \(\gamma\) by
\(F\gamma\) applies \(U\) to both values. The lemma `dense_orbits`
uses induction to extend agreement to each \(F^k I\) for \(k\ge 0\).
With the discrete topology on the target, the functions are continuous
and agree on a dense set, so they agree everywhere.

Choose a right inverse of \(p\) by surjectivity. The argument above
shows that the resulting map \(a_\gamma\) satisfies
\[
  a_\gamma(p(m))=p(\rho(\gamma)m)
\]
for every representative \(m\). This formula gives multiplicativity
from additivity of \(\rho(\gamma)\), and gives \(a_1=1\) and
\(a_{\gamma\delta}=a_\gamma a_\delta\). In particular
\(a_{\gamma^{-1}}\) supplies the inverse. Since \(I\) acts trivially,
`QuotientGroup.lift` gives \(A:\Gamma/I\to\operatorname{Aut}(X)\).

Write \(q:\Gamma\to\Gamma/I\) for the quotient map. For \(x=p(m)\)
the orbit map \(\sigma\mapsto A(\sigma)x\) pulls back along \(q\) to
the locally constant function \(\gamma\mapsto p(\rho(\gamma)m)\).
The quotient topology therefore makes every orbit map locally constant.
Evaluating at \(F\) gives \(A(q(F))=U\) on all representatives.
Surjectivity of both \(p\) and \(q\) makes the action unique.

## Characters and the second projection

If \(\chi:X\to T\) is a character with \(\chi\circ U=\chi\), apply
`dense_orbits` to \(\gamma\mapsto\chi(p(\rho(\gamma)m))\) and the
constant function with value \(\chi(p(m))\). They agree on \(I\), and
left multiplication by \(F\) leaves both values unchanged. This proves
\(\Gamma\)-invariance of the pullback. Conversely, evaluate invariance
at \(F\) and use surjectivity of \(p\).

The theorem applies `descend_orbit` to \(d\) and \(g\circ d\). The
second projection is surjective and inertia invariant, and \(Vg=gU\)
gives its Frobenius formula. This yields the second action \(B\), its
value \(V\) at \(q(F)\), and the character criterion on \(Y\) for the
same arbitrary abelian target \(T\). For every \(\gamma,m\),
\[
  B(q(\gamma))\,g(p(m))
    =g(p(\rho(\gamma)m))
    =g(A(q(\gamma))\,p(m)).
\]
Surjectivity gives equivariance of \(g\) everywhere. Uniqueness of each
action gives uniqueness of the pair.
