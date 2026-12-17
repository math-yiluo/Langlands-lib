# Proof of the reduction to maximal parabolics

`Langlands.Endoscopy.CoTempered.maximalReduction` proves
[`MaximalReductionStatement`](MaximalReduction.md). Given a tower of
co-tempered presentations with irreducible conjugate-self-dual GL blocks,
the normalized GL permutation identities (`GLNormalization`) and the
one-block scalar relations (`MaximalLIR`) imply `ScalarLIR` for the entire
tower. The conclusion concerns the action on each summand, with the
extension included in the operator and the pairing evaluated at $s_u$.
The tower supplies the packet restrictions, residual formulas and
descent maps used below.

## Passing from generators to the normalizer

Fix a summand occurrence $j$ with inclusion $e_j$ and pairing $\chi_j$.
`Presentation.Acts` says that for every vector $v$,
\[
R(u)e_j(v)=\chi_j(s_u)e_j(v).
\]
This holds at the identity. It passes to products by multiplicativity of
$R$, linearity and the character law for $s_{xy}=s_x+s_y$. For the
inverse, first multiply the equation for $x$ by $\chi_j(s_{x^{-1}})$.
The resulting right side is $e_j(v)$. Applying $R(x^{-1})$ gives the
desired equation. Thus `Presentation.of_generators` can use subgroup
closure induction on the three specified families.

For a residual generator attached to $b$, `s_res` and `Restriction`
identify the desired scalar with $c=\langle b,\pi_0\rangle_{\psi_0}$
at the inducing occurrence. Write $f=e_j(v)$. By `apply_op`,
`Residual.standard` and `Residual.extend`, the value at $g$ is
\[
  c\,\pi_M(w)\bigl(\pi_M(w^{-1})f(g)\bigr)=c\,f(g).
\]
Here `Presentation.lift` takes $w=\epsilon$ for a full even orthogonal
residual group when `evenDet` is nonzero, and $w=1$ otherwise.
`Residual.acts` uses $ww^{-1}=1$ in both cases. In particular the outer
extension retains the factor $\pi_M(\epsilon)$ until this cancellation.
The extension formula itself is a hypothesis, corresponding to the use
of twisted endoscopy and (ECR2) on p. 105.

For a permutation preserving block classes the component is zero.
`Permutations.acts` passes to the faithful model on the merged general
linear induction. Descent gives $R_\sigma\otimes 1$ on values. The GL
normalization, the input from Theorem 3.5.1, makes this the identity.
Injectivity of the model then gives the required action by scalar one.

## Cutting off the last block

Write $D$ for the original presentation, $I$ for the inner one and $O$
for the one-block presentation on the outside. The path supplied by
`Stages.through` selects occurrences $j_I,j_O$ over the given source,
ending at the same packet occurrence as $j$. In `Path.unique`,
injectivity of the outer occurrence matching recovers the intermediate
occurrence and outer summand from the endpoint. Injectivity of the inner
matching then recovers the inner summand. This uniqueness concerns
occurrences, so repeated labels cause no ambiguity. The calculation of
the action only needs the supplied path.

For an inner reflection, `Stages.inner_component` compares the associated
components in $D$ and $I$. For a good block the outer inclusion carries
the inner generator to the generator of the retained block. Equality of
block classes suffices for equality of generators, including for repeated
blocks. For other blocks parity compatibility makes both components zero.
By restriction along $O$ and equality of endpoints, `Stages.inner_pairing`
therefore identifies $\chi_j(s_{u_i})$ with the inner scalar $c$.

Let $e$ be the inclusion of $j_I$ and $U$ the outer GL space. The inner
induction hypothesis gives $R_I(u_i)e=ce$. Functoriality and linearity
of the tensor product give
\[
(1_U\otimes R_I(u_i))(1_U\otimes e)w=c(1_U\otimes e)w.
\]
In `Stages.inner_on_induction`, the values of the included outer
induction have precisely the form $(1_U\otimes e)w$. Descent gives the
left side for the reflected section. Applying the tensor identity at
each argument and using injectivity of the linear view proves the scalar
equation on this whole intermediate induction. `Stages.acts_inner` uses
`Through.factors` to restrict it to $e_j(v)$.

For the last reflection `Stages.last_component` compares its component
directly with the one in $O$, again by block class or vanishing. Write
$e_j(v)=\iota(e_{j_O}(w))$ using `Through.factors`. In `Stages.acts_last`,
`Through.last` moves the reflection through $\iota$ to the one-block
operator. The maximal relation on $e_{j_O}(w)$ and linearity of $\iota$
give the outer scalar. The common endpoint and component identify it
with the required scalar for $j$. Splitting off the last finite index
exhausts the reflections.

## Induction on the tower

With zero blocks there are no reflections and the empty permutation
acts by the identity, leaving the residual calculation. With one block
the maximal hypothesis applies directly. At each larger stage the GL
normalization supplies the permutation calculation and the maximal
hypothesis supplies the outer relation. Their remaining clauses give
the two hypotheses for the inner tower. Applying the induction hypothesis
there and the two reflection arguments above completes the generator
proof for every summand and hence the scalar relation for every $u$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.10, pp. 29–31 for the generators and scalar relation, Theorem 3.5.1
on p. 78 for the GL identity, §6.2, Lemma 6.2.1, pp. 104–105 for the
reduction, and Lemma 6.3.1(1) on p. 106 for the one-block residual formula.
