# Archimedean scalar comparison for a classical path

`ArchimedeanClassicalStatement` specializes the scalar calculation in
AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1,
pp. 153–156. It uses the classical root systems and the real and complex
Weil groups. Its representation data are hypotheses.

## Paths and actions

Take a standard classical Levi datum $L$ and two steps $a,b$ between
Levi data. Use `ClassicalWeight.Realizes` for the path $P$ on dual
weights, the cocharacter $x$ in the split centre of $L$ and the weight
cocharacters $c_β$. Use `ClassicalFold.Realizes` for the absolute path
and the folded path $R$. A returning index has signs $+,-,+$.

Over $\mathbb C$ the diagram action is trivial. Over $\mathbb R$ take
one of the actions in `ClassicalFold.Form`. The character $η$ is trivial
over $\mathbb C$ and is the component character of $W_{\mathbb R}$ over
$\mathbb R$. The distinguished Weil element $w$ is respectively $-1$ or
$j$.

`Parameter` specifies continuous finite-dimensional Weil representations
$V_β$ and pinned representations $U_β$ with carriers in `Type 0`, and a
torus evaluation $t$ on the absolute cocharacter lattice. For each
returning $β$ assume the following.

* $V_{-β}$ is equivalent to $V_β^\vee$.
* $U_β$ has the signed `RootBasis` indexed by positive absolute coroots
  whose restriction is exactly $β$, with diagram action through $η$.
* $V_β(w)$ is a Levi action times a transported $U_β(w)$. In a suitable
  ordered basis the Levi action is upper triangular, with diagonal
  entries $t(α)$ indexed by the same coroots.

## Coherent choices and multipliers

Given block presentations $H_β$ of $V_β$, there are presentations $Q_β$
unchanged outside the negatives of the returning weights. For returning
$β$, the blocks of $Q_{-β}$ are the inverses of the complex characters or
the duals of the real blocks of $H_β$, in the same order.

For each step and the composite form a multiplier by taking the product
of the $Q_β$ epsilon factors at $1/2$ on the inverted weights and dividing
by the product of rank-one factors on the inverted folded roots. Pull the
second step back to the first Levi. Over $\mathbb C$ all rank-one factors
are one. Over $\mathbb R$ the singleton, pair and unitary triple of
`ClassicalPinned.shape` give $1, λ, λ^2$ respectively, where
$λ$ is `complexRealLambda` at the chosen scales.

Simultaneously for every additive character scale $a$ and positive measure
scale $r$ with $r=\|a\|$ over $\mathbb C$ or $r^2=|a|$ over $\mathbb R$,
`Parameter.Scalar` gives
$$
 F_{\rm first} F_{\rm second} = F_{\rm direct}\, t(x).
$$
Here $x$ is included into the absolute lattice. The statement leaves open
the construction of these data for a given parameter, the identification
of $t(x)$ with the central character of an inducing representation and
the comparison of the operators on induced spaces.
