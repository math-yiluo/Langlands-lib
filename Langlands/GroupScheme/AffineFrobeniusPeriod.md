# Frobenius on affine commutative groups over finite fields

Let \(k\) be a finite field of cardinality \(q\).
`Langlands.GroupScheme.IsCardinalFrobenius G m F` specifies that the
scheme map of a commutative group endomorphism \(F\) over \(k\) is the
\(m\)-fold iterate of the \(q\)-power Frobenius. The zeroth iterate is
the identity. `Langlands.GroupScheme.AffineFrobeniusPeriodStatement`
asserts existence, uniqueness and naturality of these endomorphisms
for all commutative group schemes over \(k\).

For an affine commutative \(G\) of finite type it further asserts that
there are integers \(e\ge 0\) and \(m>0\) with
\[
  [q^e]\circ F = [q^{m+e}]_G
\]
for the indicated iterate \(F\). In Lean the two multiples are taken in
the additive group of group scheme homomorphisms. The equality concerns
scheme maps, including their action on nonreduced test schemes.

This auxiliary result is motivated by Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 7.5.3, printed pp. 123–124. Applied to
the affine kernel of a Chevalley quotient it supplies an endomorphism
\([q^e](F-[q^m])\) of the whole group that kills that kernel by
naturality. The formulation comes from a finite matrix argument. In a
faithful representation the universal matrix has commuting coefficient
matrices over \(k\). Repeated \(q\)-th powers on the finite set of such
matrices are eventually periodic. The factor \([q^e]\) allows for the
initial segment before periodicity and avoids any splitting assumption
on the unipotent part.
