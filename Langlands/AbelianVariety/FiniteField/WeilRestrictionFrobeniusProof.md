# Proof of the Frobenius substitution for Weil restriction

`Langlands.AbelianVariety.weilRestrictionFrobenius` proves
`WeilRestrictionFrobeniusStatement` for all finite fields \(k,K\) in `Type`
with a \(k\)-algebra structure on \(K\), and all abelian varieties \(B/K\).
Write \(q=\#k\), \(d=[K:k]>0\) and \(F_C\) for the Frobenius of a variety
\(C\) relative to the cardinality of its ground field. The witness \(A/k\)
is the abelian scheme given by `finiteSeparableWeilRestriction`, viewed as
an abelian variety. Its counit is \(\varepsilon:A_K\to B\).

## Isolating one factor

Set \(P_i=\varepsilon\circ(F_A^i)_K\). The comparison
`baseChange_map_fieldFrobenius_pow` and naturality over \(K\) give
\(P_{i+d}=F_B\circ P_i\). The main geometric step, `section_exists`, constructs
a homomorphism \(\delta:B\to A_K\) with
\[
 P_0\circ\delta=1_B,\qquad P_i\circ\delta=0\quad (0<i<d).
\]

Regard \(B\) as a \(k\)-scheme and write \(t:B\to\operatorname{Spec}K\)
for its structure map over \(K\). The graph \(s=(1_B,t)\) in
\(B\times_k\operatorname{Spec}K\) is open and closed because it is a
section of a separated étale morphism. Glue the identity on that copy of
\(B\) to the zero map on the complement, using the second projection for
the base map. The universal property produces a \(k\)-map \(p:B\to A\).
The composite of \((p,t):B\to A_K\) with \(P_i\) evaluates the glued map
on \((F_{B/k}^i,t)\), where \(F_{B/k}\) here denotes the absolute
\(q\)-power map on the underlying \(k\)-scheme. This follows by naturality
of absolute Frobenius for \(p\).

For \(0<i<d\), `offDiagonal` shows that this last graph misses \(s\).
Mapping by \(t\) on the first factor gives sections of the second projection
from \(\operatorname{Spec}K\times_k\operatorname{Spec}K\). If they met,
formal unramifiedness would make these sections equal. But the \(q\)-power
automorphism of \(K\) has order \(d\). Thus the composites have the required
values. Subtracting the value at the identity preserves these composites,
since both the identity and the zero homomorphism preserve zero. By
`fieldPointedMorphismRigidity` the normalized map is a homomorphism.

## Annihilators

The additive map \(u\mapsto\varepsilon\circ u_K\) on endomorphisms of
\(A\) is injective by the universal property at \(A\). On endomorphisms of
\(B\), precomposition with \(F_B\) is injective by dominance, reducedness
of the smooth source and separatedness of the target. Tensoring with
\(\mathbb Q\) preserves both injections. The lemma `block` extends an
identity on powers with exponents \(dn+i\) to evaluation of polynomials
\(f(X^d)X^i\) by rational linearity.

If \(f(F_B)=0\), the first injection and \(P_{dn}=F_B^n\circ\varepsilon\)
give \(f(F_A^d)=0\). Conversely, let \(p(F_A)=0\) and write
\[
 p(X)=\sum_{j=0}^{d-1}f_j(X^d)X^j.
\]
For each \(i<d\), multiply by \(X^{d-i}\), evaluate at \(F_A\), base change
and compose on the two sides with \(\delta\) and \(\varepsilon\). By
`shift_proj`, \(P_{d-i+j}\circ\delta\) vanishes for \(j\ne i\) and equals
\(F_B\) for \(j=i\). The resulting equality is
\(f_i(F_B)\circ F_B=0\). The second injection yields \(f_i(F_B)=0\).
Hence \(m_B\) divides each \(f_i\) and \(m_B(X^d)\) divides \(p\), where
\(m_B\) is the rational minimal polynomial of \(F_B\).

Taking the two minimal polynomials in these implications gives mutual
divisibility. Integrality of Frobenius gives monicity, so the polynomials
are equal. `minpoly_compare` transfers the result along the injective
algebra map `end0ToAbelianScheme` to the `frobenius0` convention. The
argument requires no nontriviality of the endomorphism rings and includes
the zero variety.

The motivating substitution is Tate, *Classes d’isogénie des variétés
abéliennes sur un corps fini*, Exposé 352, §3, proof of Lemma 1, printed
p. 100 (PDF p. 7), equation (5), `tate-1968-classes-isogenie-bourbaki-352`,
SHA-256 `a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`.
Tate treats characteristic polynomials in the simple case using induction
of Tate modules. The counit calculation above gives the minimal polynomial
formula directly for arbitrary abelian varieties.
