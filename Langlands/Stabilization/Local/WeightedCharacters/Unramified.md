# Unramified weighted characters and descent

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1181–1182, give the ordinary recursion (1), its stable version (2)
and the endoscopic sum in the proposition on p. 1182. `UnramifiedDescentStatement`
is the combinatorial implication in the proof of that proposition.

## Data and conventions

Fix the base Levi $\tilde M$, its endoscopic datum $M'$ and unramified parameters
$c^V$ coming from $M'$. The ambient Levi spaces containing $\tilde M$ form a finite
index type $\Lambda$. `UnramifiedSystem` records the split components in a common
Euclidean space and the centre data entering descent. As in `DescentFibre`, $Z$ is
the full fixed centre of $\widehat{M'}$, $T$ its connected part, $A_L$ the connected
ambient fixed centre in $T$, and $D_{L,t}$ the full fixed centre of the group for
the translate $t\in T/A_L$. The base endoscopic element is absorbed into the
origin of these translates. `support` lists the contributing classes. Thus
`transfer` uses the connected-centre expression on p. 1175,

$$
(\mathcal T f)_L=\sum_{t\in\mathrm{support}(L)}
 [D_{L,t}\cap T:A_L]^{-1} f_L(t).
$$

The `pairs` at $L$ list the ordered pairs $(P,Q)$ of intermediate Levi spaces
with nonzero descent coefficient. The map `project` sends $t$ to the two
classes $t_P,t_Q$ by the quotient projections. `Compatible` requires the
centre hypotheses for the expression above, complementarity of the split
components, $A_PA_Q=T$ and finite $[A_P\cap A_Q:A_L]$. Whenever both intermediate
classes occur in their supports it requires $t$ in the ambient support and
$D_{L,t}\subset D_{P,t_P}\cap D_{Q,t_Q}$. The theorem takes these precise
projection and support properties as hypotheses. It does not construct endoscopic
data from subgroups.

## Recursion and comparison

`WeightTree` describes the recursive splitting $A=A_1\sqcup A_2$ down to
singletons. A decomposition of a nonempty weight set has each of its weights at
exactly one leaf. The recursion also accepts repeated labels. At a join the
ordinary and stable values are respectively

$$
 \sum_{P,Q} d_{\tilde M}^{L}(P,Q) r_P(A_1)r_Q(A_2),\qquad
 \sum_{P,Q} e_{M'}^{L'(t)}(P'(t_P),Q'(t_Q))
 s_{P,t_P}(A_1)s_{Q,t_Q}(A_2).
$$

The stable summands are zero unless both projected classes occur. `descentD`
uses the Euclidean measure factor and `descentE` divides it by the full fixed
centre index. `endoscopic` applies $\mathcal T$ to the stable value.

The inputs at the leaves are functions of the spectral parameter. For a proper
maximal Levi these are the rank-one terms, with zero assigned in higher relative
rank as on p. 1181. The rank-zero value must be distinguished when using the
usual family normalization. A family with value one at the origin contributes
one for $L=\tilde M$. Applying the zero convention even there would kill both
terms in a rank-one join. The theorem imposes no numerical leaf convention and
requires the single-weight transfer identity at **every** Levi, including the base.

The conclusion says that $\mathcal T$ intertwines the two recursions and hence
$r_L(A)=r^\mathcal E_L(A)$ for every tree, on the common filter of regular
parameters. A punctured neighborhood filter can encode equality of germs.
Meromorphy and the leaf identities are separate inputs to the application.
For any two trees the equality of their ordinary values is equivalent to equality
of their endoscopic sums. This implication alone gives no equality between the
individual stable summands.
