# Descent by standard degree for classical groups

`Langlands.Endoscopy.Classification.standardDescent Q` proves
[`StandardDescentStatement Q`](StandardDegree.md) for any type `Q` of extension labels.
Write $N(G)$ for `G.degree`. The relation `Index.Smaller` compares indices by
$N(H)<N(G)$, even when they belong to different families. It is the relation of
`measure Index.degree`, so its well-foundedness follows from that of strict order
on the natural numbers. Distinct indices of equal degree are incomparable.

For `M : G.ProperLevi`, let $G_0$ be `M.residual` and let $s$ be the sum of
`M.blocks`. The list is nonempty and each entry is positive, so `List.sum_pos`
gives $0<s$. Adding $s$ gives $s<s+s=2s$. By `M.balance`,

$$N(G)=N(G_0)+2s.$$

Since $2s>0$, this gives $N(G_0)<N(G)$. For each block size $k$,
`List.le_sum_of_mem` gives the first inequality in

$$k\le s<2s\le N(G_0)+2s=N(G).$$

The last bound uses only the nonnegativity of the residual degree. In particular,
the argument includes degree-zero residuals. The family and boundary conditions
restrict the allowed Levi data but play no role in these inequalities.

The numerical argument comes from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
In §1.10, p. 29, each general linear summand and its conjugate dual contribute
equal dimensions, giving the factor two in the balance. Hypothesis 1.10.4,
pp. 32–33, uses strict descent in standard dimension across all classical groups.
The theorem proves the numerical descent for the given Levi data. Constructing
packets and identifying the data of actual parabolics are separate questions.
