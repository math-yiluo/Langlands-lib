# Change of basis on elliptic Paley–Wiener spaces

For a single Levi space, MW IV.1.5 compares two sets of coordinates
on the space of elliptic distributions. Each change of basis respects
infinitesimal character. Thus the size $d$ from IV.1.4, the norm of the
infinitesimal character parameter, is constant on a block. The parameter
space for twists is common to both descriptions. Conditions (6) and (7)
give uniform bounds on the number of terms and the coefficients in either
direction. `PW.PaleyWienerChangeStatement` isolates the analytic implication
of those conditions.

Let $P,Q$ be Paley–Wiener data with index sets $I,J$. A matrix `A : Rows P Q`
specifies finite sets $S_j\subset I$ and coefficients $a_{ji}$ for which
$|S_j|\le M$ and $|a_{ji}|\le C$ on $S_j$. The action `A.raw` is

$$
(Af)_j(w) = \sum_{i\in S_j} a_{ji} f_i(w).
$$

Entries outside $S_j$ are ignored. Each selected column has the dimension
and size of the row. `Rows.transport` identifies parameter spaces in the
chosen coordinates using the equality of dimensions. In particular no
change of variables is needed for the norm or real projection.

Assume that two such matrices $A,B$ act inversely on unrestricted
families. At each radius $r>0$, each matrix acts by a continuous linear
map on the corresponding stages. In the notation of `Rows.ActsOnStage`,
for the full seminorm in degree $N$ the estimate is

$$
p^Q_{r,N}(Af) \le M C\, p^P_{r,N}(f),
$$

and likewise with the constants of $B$ in the reverse direction. On the
locally convex inductive limits these formulas give a complex linear
homeomorphism with inverse given by $B$.

The result assumes the matrix hypotheses. Establishing them for the two
bases of distributions and passing to Weyl invariants are separate steps
of IV.1.5.

The source is Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), IV.1.4–5, printed pp. 433 and 436–438, especially
(6)–(7) on p. 437. The explicit seminorm estimate is a quantitative form
of the globalization argument. The registered source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
