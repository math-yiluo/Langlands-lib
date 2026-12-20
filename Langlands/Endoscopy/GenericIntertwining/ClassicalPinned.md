# The two decompositions of the pinned Weil action

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1, pp. 154–156,
computes a determinant first over the weights of the split centre of the
dual Levi and then over reduced roots. `ClassicalPinnedStatement` compares
these decompositions before applying the determinant.

Take a standard classical Levi datum $L$ with one of the actions `Form`,
and two relative steps with the weight path and orbit-sum path specified
by `ClassicalWeight.Realizes` and `ClassicalFold.Realizes`. Let $P$ and $R$
be those paths. Use the exact group of continuous complex representations
of a group $G$ with a topology and a continuous character $\eta$ of square
one. In the application $G$ is a Weil group and the character describes
the diagram action.

For each returning weight $\beta$ of $P$, assume a representation $V_\beta$
with a `RootBasis`. Its basis is indexed by all positive absolute coroots
restricting to $\beta$. The kernel of $\eta$ acts trivially. Outside the
kernel the action carries each line to its diagram translate with reciprocal
coefficients on exchanged pairs. On fixed lines the coefficient is $-1$
in odd unitary type and $1$ otherwise. These are hypotheses on matrices.

There is a family of exact classes indexed by $\beta$ and returning labels
$z$ of $R$. Its row sums are $[V_\beta]$. Write $t=[1]$ and $s=[\eta]$.
The column sums are $t$ for a fixed singleton, $t+s$ for a pair and
$t+s+s$ for the unitary triple. The shape is unchanged under $z\mapsto-z$.
The statement does not construct the pinned root basis or compare the
resulting character classes with induced representations over local fields.
