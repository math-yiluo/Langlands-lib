# The coset character for a continuous dual torus automorphism

`Langlands.Endoscopy.Principal.SpectralCharacterContinuousStatement` isolates a deduction in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix E,
pp. 199–202 (especially Lemma E.5.2 and the first comparison on p. 201).
For reciprocity see also Appendix F.2, pp. 203–205, and F.5, pp. 207–209.
Source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The local field may be archimedean or nonarchimedean of characteristic zero.

## The parameters of the deduction

This formulation uses the Weil classes and coset character of
[the spectral character construction](SpectralCharacter.md). It adds
`Continuous θT` to the hypotheses of `SpectralCharacterStatement`.

In the principal datum write $J=\widehat G$, $T=\widehat D$ and use $G,D$
in the Lean statement for the groups of rational points of the ambient group
and its quotient by the derived group. The simply connected derived group
hypothesis enters through the supplied topological group isomorphism
$e:T\simeq Z(J)$. Both Weil equivariance and compatibility with the indicated
dual automorphisms are explicit. The dual torus automorphism $\theta_T$
must be continuous, as it is for the action of an algebraic automorphism
on complex torus points. Identifying these groups, actions and maps
for the given pinning is an application hypothesis.

For the two embeddings agreeing on $\widehat H$, take the $\alpha$ of
`Langlands.Endoscopy.embeddingVariation`. The relation is
$\xi'(p)=(\alpha(p_W),1)\xi(p)$. The statement here takes just the continuity,
cocycle and central coboundary parts of its conclusion. With $g$ denoting the
Weil action on $J$, the latter reads
$$
 \alpha(s)^{-1}\theta_J(\alpha(s))=z^{-1}g(s)(z).
$$
The centralizer input for that earlier calculation can be obtained from
`pinnedFixedCentralizer` and `PinnedFixedCentralizerStatement.of_range_eq`
under their represented fixed subgroup and image hypotheses.

`WeilClasses τ` is the group of **continuous** cocycles on $W_F$ for the
action $\tau$ on $T$, modulo those of the form $s\mapsto t^{-1}\tau(s)t$.
The topology of the complex torus is used in continuity. The supplied
`TorusReciprocity` is a multiplicative equivalence
$$
 R:H^1_{\rm cts}(W_F,\widehat D)\longrightarrow
 \operatorname{Hom}_{\rm cts}(D(F),\mathbb C^\times).
$$
Use Artin normalization. `ArtinOnCocharacters` formulates the rank-one
checks with $K=F^\times$, rational cocharacters $\lambda_i$ and their
Weil-invariant dual evaluations $e_i$. For a lift $w_x$ of the Artin image
of $x$ in the Weil abelianization, $R([\beta])(\lambda_i(x))=e_i(\beta(w_x))$.
In particular a uniformizer corresponds to arithmetic Frobenius modulo
inertia at a finite place. These checks alone need not determine a map on a
nonsplit torus. The full normalized map is external. The formal implication
only uses its functoriality `ThetaNatural`, written for the dual map giving
pullback by $\theta_D$. If using inverse pullback for the dual action, one
can apply the fixed-class calculation to the inverse automorphism, since a
class fixed by an automorphism is fixed by its inverse.

## Claimed implication and the coefficient calculation

Transport to $\beta=e^{-1}\alpha$. This is continuous by continuity of
$\alpha$ and of the inverse isomorphism. The hypothesis `Continuous θT`
then gives continuity of $\gamma=\theta_T\circ\beta$. The two equivariances
and the central coboundary equation give, for $t=e^{-1}z$,
$$
 \gamma(s)=\beta(s)\, t^{-1}\tau(s)(t).
$$
The right side satisfies the cocycle law since $T$ is abelian. Its boundary
factor is continuous as the quotient of the two continuous maps. This last
step matters because the abstract action $\tau$ has no assumed continuity
in $s$. Thus $[\gamma]=[\beta]$, which makes
$\chi_D=R([\beta])$ invariant without requiring $\gamma=\beta$.
The continuous equivariant quotient map $q$ gives $\chi=\chi_D\circ q$.
Surjectivity on rational points is unnecessary. `GeneratesTwist` requires
$a$ to generate the discrete component group $A$ by integral powers and its
faithful action $\varphi$ to send $a$ to $\theta$. Thus $a$ has precisely
the order of $\theta$, also for the identity and infinite order. Invariance
extends to every power. `cosetCharacter` constructs the homomorphism
$\widetilde\chi(\delta,b)=\chi_D(q\delta)$ given that invariance. The
statement includes continuity in the product topology, restriction to
$\chi$, value one at $a$ and evaluation on $\delta\rtimes a$.

The general implication is a proposition target. The theorem
`cosetCharacter_coefficient` proves the corresponding coefficient formula by
linearity, multiplicativity of the representation and evaluation of the first
coordinate. It applies to any linear functional on the representation module.
No analytic character formula, comparison of absolute transfer factors or
construction of reciprocity is asserted here.
