# The torus factor of the rank-one Bruhat decomposition in the cover

The module `Langlands.Covering.KazhdanPatterson.KPSimpleBruhatTorus` works in
a cover of \(\mathrm{GL}_{m+1}(F)\) with an element \(g\) of the cover and the
canonical lift \(\tilde u\) of an adjacent root subgroup. For every \(s\in F\)
it writes \(g^{-1}\tilde u(s)\) as an upper unipotent element, a middle factor
\(T(s)\) and a conjugated unipotent element; this is a rearrangement of the
definition of \(T(s)\). When \(g\) lies over the adjacent transposition and
\(s\in F^\times\), the middle factor \(T(s)\) lies in the covered diagonal
torus. At \(s=0\) the field inverse gives \(T(0)=g^{-1}\), which lies over the
transposition matrix. When moreover the cocycle is
`torusPairing H c` on the diagonal torus and its coefficients are killed by
\(n\) (hypotheses `hσ` and `hA` of the section on homogeneity), it shows that
\(T(y^n s)=z_y\,T(s)\) for \(y,s\in F^\times\) and a central element \(z_y\) of
the covered torus. This homogeneity controls the integrand of the
intertwining integral of a simple reflection far out.

## Matrix identities

Let \(k,k'\in\{0,\dots,m\}\) and let \(w\) be the permutation matrix
`permutation (m + 1) F (simpleReflection k k')` of the transposition of \(k\)
and \(k'\). Write \(u(b)\) for `transvectionUnit k k' h b`, the matrix
\(1+bE_{kk'}\).

- `permutation_simpleReflection_inv`, `permutation_simpleReflection_mul_self`:
  \(w^{-1}=w\) and \(w^2=1\).
- `permutation_simpleReflection_conj_transvectionUnit`:
  \(w^{-1}(1+bE_{kk'})w=1+bE_{k'k}\).
- `transvectionUnit_bruhat_diagonalUnits`: for \(c\in F^\times\),
  \[
    u(-c^{-1})\,w^{-1}\,u(c)\,\bigl(w^{-1}u(-c^{-1})\,w\bigr)
  \]
  is the diagonal matrix with \(-c^{-1}\) at \(k\), \(c\) at \(k'\) and \(1\)
  elsewhere. Move \(w^{-1}\) past \(u(c)\), which turns it into
  \(1+cE_{k'k}\). The product \(u(-c^{-1})(1+cE_{k'k})u(-c^{-1})\) is the
  Weyl matrix of the root (`toGL_rootWeylMatrix`). It equals \(w\) times a
  diagonal matrix, and conjugation by \(w\) permutes the diagonal entries
  (`permutation_inv_conj_diagonalUnits`).

## The cover

Let \(\sigma\) be a central cocycle of \(\mathrm{GL}_{m+1}(F)\) with
coefficients in \(\mu_n(F)\), with \((n:F)\neq0\), and let \(k'=k+1\). Write
\(\tilde u(b)\) for `kpTransvectionLift σ hn hk b`, the lift of \(u(b)\) through
the canonical lift of the upper unipotent group.

- `kpTransvectionLift_add`, `_zero`, `_neg`: \(b\mapsto\tilde u(b)\) is a
  homomorphism from the additive group of \(F\). The canonical lift of the
  upper unipotent group is a homomorphism, and
  \(u(a+b)=u(a)u(b)\).
- `kpSimpleBruhatTorus hn hk g s` is
  \[
    T(s)=\tilde u(-s^{-1})\,g^{-1}\,\tilde u(s)\,\bigl(g^{-1}\tilde u(-s^{-1})\,g\bigr)
  \]
  for any \(g\) in the cover and \(s\in F\), with the field inverse
  (\(0^{-1}=0\)).
- `kpSimpleBruhat_eq`: for every \(s\in F\), the factorization
  \(g^{-1}\tilde u(s)=\tilde u(s^{-1})\,T(s)\,\bigl(g^{-1}\tilde u(s^{-1})\,g\bigr)\).
  This is a rearrangement of the definition, using \(\tilde u(-b)=\tilde u(b)^{-1}\).
- `kpSimpleBruhatTorus_zero`: \(T(0)=g^{-1}\), since every factor
  \(\tilde u(\pm0^{-1})=\tilde u(0)\) is \(1\).

From now on \(g\) lies over \(w\).

- `projection_kpSimpleBruhatTorus`: for \(s\in F^\times\), \(T(s)\) lies
  over the diagonal matrix with \(-s^{-1}\) at \(k\) and \(s\) at \(k'\). This
  is `transvectionUnit_bruhat_diagonalUnits`.
- `kpSimpleBruhatTorus_mem`: so for \(s\in F^\times\), \(T(s)\) lies in the
  preimage of the diagonal torus, `leviPreimage (singletons (m + 1)) σ`.
- `mul_self_mem_center`: \(g^2\) lies over \(w^2=1\), so it is central.

## Homogeneity

Assume in addition that the cocycle restricted to the diagonal torus is the
pairing `torusPairing H c` of a bimultiplicative \(H\) (hypothesis `hσ`) and
that every coefficient has \(n\)-th power \(1\) (hypothesis `hA`). For
\(y\in F^\times\) let \(t\) be the section of \(\sigma\) at the diagonal
matrix with \(y^n\) at \(k\) and \(1\) elsewhere. This is the value of
`kpTorusPowerSection` at `Pi.mulSingle k y`. That element is central in the
covered torus.

- `kpSimpleCenter hg H c hA hσ y` is \(z_y=(g^{-1}tg)\,t^{-1}\), as an element
  of the centre of the covered torus. Conjugation by \(g\) preserves the
  covered torus and its centre (`torusPermutationConj`), so \(z_y\) is central
  there. `kpSimpleCenter_coe` unfolds it in the cover.
- `kpSimpleBruhatTorus_pow_mul`: for \(y,s\in F^\times\),
  \[
    T(y^n s)=z_y\,T(s).
  \]

Proof. Write \(a=y^n\) and \(t'=g^{-1}tg\). The element \(t\) lies over
\(\operatorname{diag}(\dots,a,\dots,1,\dots)\) (with \(a\) at \(k\) and \(1\) at
\(k'\)), and \(t'\) lies over the same matrix with these two entries exchanged.
Conjugation by covered torus elements acts on the canonical root lifts through
the root (`inv_mul_kpTransvectionLift_mul`). Hence
\(t\,\tilde u(\beta)\,t^{-1}=\tilde u(a\beta)\) and
\(t'^{-1}\tilde u(\beta)\,t'=\tilde u(a\beta)\). Since \(g^2\) is central,
\(t\,g^{-1}=g^{-1}t'\), \(t'g^{-1}=g^{-1}t\) and \(t'\,g\,t^{-1}=g\). Moving
\(t'\) from the left of \(T(s)\) to the right, through each factor in turn,
gives \(t'\,T(s)\,t^{-1}=T(as)\). Finally \(t\) is central in the covered
torus and \(T(s)\) lies there, so \(t'\,T(s)\,t^{-1}=t'\,t^{-1}\,T(s)=z_y\,T(s)\).

Only the centrality of \(g^2\) and of \(t\) and the action of covered torus
elements on root lifts are used. No formula for \(z_y\) in terms of the cocycle
is needed.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770),
§ I.2, p. 64 (PDF p. 31), write \(s^{-1}(I+\xi e_\alpha)\) as a lifted
torus element times lifted unipotent elements in the same way. They then split
the far part of the intertwining integral into classes of \(\xi\) modulo
\(n\)-th powers. The homogeneity under \(n\)-th powers proved here, with an
explicit central element, is worked out for the Lean definitions.
