# Cancelling local factors in two global character identities

The module `Langlands.Endoscopy.Real.LocalFormProduct` states the algebraic
step in the proof of Lemma E.3.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix E.3, printed pp. 197–199. The PDF
`agikms-2410-13504-v3-pdf` has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Both propositions in `Langlands.Endoscopy.Real` are statement definitions.
The construction of the globalizations, the existence and matching properties
of transfers, and the spectral identities are outside their scope.

## Local data and pure tests

On p. 197 the twisted character evaluated on a test is a multiple of the
stable form evaluated on its transfer. `LocalFormPair` gives the two complex
linear forms $N$ (`twisted`) and $G$ (`stable`) on a common vector space of
available tests. With a supplied linear transfer $T:X\to Y$,
`LocalFormPair.ofTransfer N G₀ T` uses $X$ and $G=G_0\circ T$. One can also
take the common space to be a linear subspace of matching pairs of compactly
supported smooth functions, pulling the forms back by the two projections.
This requires no choice of a transfer operator. Equality always concerns
these pulled-back forms.

`LocalFormFamily A S` groups one distinguished real place $u$, auxiliary
real places $a\in A$, and retained finite places $s\in S$. The spaces and
forms can vary with the place. For finite index types, `ProductIdentity`
requires, for **every** independently chosen tuple $(x,(y_a),(z_s))$,

$$
 N_u(x)\prod_{a\in A} N_a(y_a)\prod_{s\in S} N_s(z_s)
 =G_u(x)\prod_{a\in A} G_a(y_a)\prod_{s\in S} G_s(z_s).
$$

This is the finite product premise extracted from the identity at the end
of p. 198. For a restricted product, fix the tests at all omitted places at
unramified references giving value one on both sides, and keep all other
finite places in $S$. One must justify this normalization and the product
premise in the application.

`LocalIdentities c b` requires $N_u=cG_u$, $N_a=bG_a$ for every $a$, and
$N_s=G_s$ for every $s$. It also requires `HasNonzeroTest` at **each**
place, including $u$. Thus some available test gives a nonzero stable value
there. In the transfer model, nonvanishing of $G_0$ somewhere on $Y$ would
be insufficient if $G_0$ vanished on the image of $T$. These witnesses
make explicit the cancellations on pp. 198–199.

## The two statements

`LocalFormProductStatement` asks for $c b^{|A|}=1$ under these two
premises. Indeed, independent witnesses give a tuple with nonzero stable
product, and the local identities multiply that product by $c b^{|A|}$.
The scalar variables range over $\mathbb C$. Although the source uses
nonzero proportionality constants, the cancellation only needs the
nonvanishing of the stable product. An empty auxiliary set gives $c=1$
without determining $b$.

`ConsecutiveLocalFormProductsStatement` takes a second family with its own
index types, test spaces and forms. It requires $|A'|=|A|+1$ and both
premises for each family **with the same $c,b$**. On p. 198 the real
places $u_i$ have the prescribed parameter $\phi$, and condition (♭)
uses a single square-integrable $\phi_{\rm gen}$ in relative general
position at all other real places in both fields under the chosen
identifications. Thus $c=c(\phi)$ and $b=c(\phi_{\rm gen})$ apply to
both fields. Relative general position alone would not identify scalars
for unrelated parameters.

For degrees $d$ and $d+1$ the exponents are $d-1$ and $d$, respectively.
The second scalar product equals the first times $b$, so the two relations
on p. 199 force $b=1$ and then $c=1$. The conclusion includes
`RealFormsAgree` for each family, equality of linear forms at the
distinguished place and at each auxiliary place by the local identities.
The abstract statements impose no lower bound on the degree. The source
uses $d>1$ for the simple trace formula.

## Degrees two and three

The Lean `example` takes both statements as hypotheses. It specializes
`degreeTwoFamily d a s` to one auxiliary index `()` and
`degreeThreeFamily d' a₀ a₁ s'` to two indices `false` and `true`.
Each family retains a `Unit` index for its finite place. In particular the
first product compares $N_d(x)N_a(y)N_s(z)$ with the corresponding stable
product, and the second compares
$N_{d'}(x')N_{a_0}(y_0)N_{a_1}(y_1)N_{s'}(z')$ with its stable product.
Here $d,d'$ label the distinguished pairs. The term uses the cardinalities
of `Unit` and `Bool` to obtain $cb=1$, $cb^2=1$ and the consecutive count,
then extracts $c=b=1$ and all five real form equalities. The example
checks the specialization without proving either general statement.
