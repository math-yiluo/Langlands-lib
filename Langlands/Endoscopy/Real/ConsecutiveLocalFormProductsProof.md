# Agreement of real local forms in consecutive degrees

`Langlands.Endoscopy.Real.consecutiveLocalFormProducts` proves
[`ConsecutiveLocalFormProductsStatement`](LocalFormProduct.md), the scalar
comparison in the proof of AGIKMS, Lemma E.3.1 (arXiv:2410.13504v3,
pp. 198–199). The two globalizations in that argument have degrees $d$ and
$d+1$. Each has one distinguished real place with parameter $\phi$.
Condition (♭) on p. 198 gives the same $\phi_{\rm gen}$ at all auxiliary
real places in both fields. This explains why the two `LocalIdentities`
hypotheses share $c=c(\phi)$ and $b=c(\phi_{\rm gen})$. The proof takes
the product identities and these local hypotheses as given.

Apply [`localFormProduct`](LocalFormProductProof.md) to each family
separately. The test spaces and index types may differ. Writing $n=|A|$
for the first auxiliary count, the cardinality hypothesis gives
$|A'|=n+1$. The two scalar equations on p. 199 therefore read

$$
c b^n = 1, \qquad c b^{n+1}=1.
$$

In the second equation `pow_succ` and associativity rewrite the left side
as $(c b^n)b$. The first equation reduces this to $b$, so $b=1$.
Substitution in the first equation gives $c=1$. This argument also works
when $n=0$.

For each family, rewrite the distinguished twisted form using its local
identity and $c=1$. For each auxiliary index do the same with $b=1$.
In every case `one_smul` leaves the stable form on the same space of tests,
which proves both `RealFormsAgree` conclusions.
