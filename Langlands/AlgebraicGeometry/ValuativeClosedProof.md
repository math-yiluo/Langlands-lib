# Relative closedness of constructible jet loci by specialization

`Langlands.AffineJet.valuativeClosed` proves `ValuativeClosedStatement` from
`JetSpecialization`. Let $S$ be constructible in the length-$N$ jet space and
let $Z$ be locally closed with $S\subseteq Z$. Under the stated valuation-ring
test, the proof shows
$$
S=Z\cap\overline S.
$$

Write $A=k[X_{j,i}\mid (j,i)\in J\times\mathrm{Fin}(N)]$. Since $J$ is
finite, $A$ is Noetherian. Its spectrum is Noetherian and quasi-sober.
For $q\in Z\cap\overline S$, the lemma
`Langlands.AlgebraicGeometry.exists_specializes_of_mem_closure_of_isConstructible`
gives a point $p\in S$ specializing to $q$. As prime ideals of $A$ these
satisfy $p\subseteq q$.

The private lemma `valuation_pair` works for any such pair of primes in a
commutative ring. Take $K$ to be an algebraic closure of $\kappa(p)$.
The map $A\to K$ has kernel $p$, so every element outside $q$ maps to a
unit. The induced map $A_q\to K$ factors through a local homomorphism
$A_q\to R$ for a valuation subring $R$ of $K$, by
`IsLocalRing.exists_factor_valuationRing`. Write $g$ for the resulting map
$A\to R$. Its composite with $R\hookrightarrow K$ still has kernel $p$.
Locality implies that the maximal ideal of $R$ contracts to the maximal
ideal of $A_q$, which contracts to $q$ in $A$. Thus the composite of $g$
with the residue map has kernel $q$. The construction keeps $K$ in the
universe of $A$, as required by the test.

For the jet ring, restrict $g$ to the constants to obtain $\varphi:k\to R$
and put $z_{j,i}=g(X_{j,i})$. Evaluation at $(\varphi,z)$ agrees with $g$
on constants and variables, hence on all of $A$. Evaluation commutes with
both field maps out of $R$, so the two points in the test are precisely
$p$ and $q$. The test gives $q\in S$, proving the reverse inclusion in the
displayed equality. The forward inclusion follows from $S\subseteq Z$.

On $Z$ the inverse image of $S$ therefore equals that of the closed set
$\overline S$, proving relative closedness. In the ambient jet space the
same equality exhibits $S$ as the intersection of a locally closed set
and a closed set, hence as locally closed.
