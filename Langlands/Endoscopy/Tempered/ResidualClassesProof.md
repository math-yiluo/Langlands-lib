# Fixed connected classes and their labels

`Langlands.Endoscopy.Tempered.residualClasses` proves
[`ResidualClassesStatement`](ResidualClassesStatement.md). The restriction
and pairing conventions come from Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv 2410.13504v3, Remark 1.6.2 (pp. 22–23). The construction
isolates the residual classes for the sum over fixed Levi representations
in §D.2 (pp. 181–182).

## Restriction and class representatives

Write $H$ for the open subgroup of points of the identity component and
$\pi_b$ for the model of full packet occurrence $b$. At positive degree,
`PacketTable.group_eq` and `PacketTable.components` identify the index of
$H$ with the catalog index. This is two for the even orthogonal group and
one otherwise. In either case $H$ is normal and of finite index. Each
$\pi_b$ is admissible and irreducible by construction of its label.
Hence [`residualSplitting`](ResidualSplittingProof.md) gives admissibility
of $\pi_b|_H$ and a finite splitting into admissible irreducibles with
index type in `Type 0`. Choosing one splitting for each $b$ proves the
existence clause.

Now let $S$ be **any** family of splittings as in the statement. Write
$\sigma_{b,k}$ for its summands. On the finite type `Occ S` of pairs
$(b,k)$, take equivalence to mean that the two summands are isomorphic as
$H$-representations. `numberClasses` identifies the quotient with
$\mathrm{Fin}(n)$ and chooses a representative `pick d` of each class
$d$. The quotient map followed by this numbering gives the tag of every
pair. The model $L_d$ is the summand at `pick d`, so it inherits
admissibility and irreducibility. Every tag occurs, distinct tags have
inequivalent models, and each summand is equivalent to the model of its
tag. All original pairs remain available for sums with multiplicities.

## Descent of connected signs

Multiplicity freeness makes the full label map injective, so equal full
labels have equal pairings. Given $z$ in `ConnectedElements B x`, the
hypothesis `ResidualComponent` supplies the component data for $(z,1)$.
Indeed, in the even orthogonal case $z$ belongs to the determinant kernel,
so the rule for choosing the representative gives $1$. In the other
cases the representative is always $1$.

Put $c_b(z)=\texttt{B.sign}\,x\,b\,z$. Suppose
$e\colon\sigma_{a,j}\simeq\sigma_{b,k}$ and write $i$ and $q$ for the
inclusions and projections of the splittings. Apply
[`residualNaturality`](ResidualNaturalityProof.md) at $(z,1)$ to
$f=i_{b,k}e q_{a,j}$. Since $\pi_a(1)$ and $\pi_b(1)$ act as the identity,

$$f(c_a(z)v)=c_b(z)f(v).$$

Choose $y\ne 0$ in $\sigma_{b,k}$, possible by irreducibility. Substitute
$v=i_{a,j}(e^{-1}y)$ and apply $q_{b,k}$. Both retractions cancel their
inclusions, giving $c_a(z)y=c_b(z)y$. Thus the two signs agree. Defining
the label of $d$ by the sign at the full occurrence of `pick d` gives the
required equality for every summand with tag $d$. Distinct tags need not
be distinguished by this argument.

## Fixedness for the specified component

For the original $(s,\epsilon)$ and any automorphism $\theta$ of $H$
induced by conjugation by $\epsilon$, apply
[`residualDescent`](ResidualDescentProof.md) to $S$, the models $L_d$,
the tags and `pick`. Its hypotheses use the given pairing and component
data, equality of pairings on equal full labels, admissibility of the
restrictions, the summand equivalences and the fact that `pick` is a
section of the tag map. Its family of extensions gives an equivalence
$L_d\simeq L_d\circ\theta$ for every $d$, as required.
