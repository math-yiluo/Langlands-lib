# Character cocycles and the idèle-class obstruction

In the proof of Lemma 3.5.3 of Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, the vanishing of
the inverse limit of the degree-one cokernels uses their duality with a
quotient of $H^1(F,M_i)$. The following is a derived sufficient condition
for the detection step, expressed in the permutation resolution
$0\to X_i\to Y_i\to M_i\to 0$ of `Resolution`.

A `CharacterLift` is a locally constant map $b:\Gamma_F\to Y_i$ whose
projection $z$ to $M_i$ is crossed. Its `boundary` is the relation
$$
  d b(g,h)=b(g)+g b(h)-b(gh)\in X_i.
$$
For an equivariant geometric idèle point $u$ on $X_i$, write $\bar u$ for
its composite with the quotient to geometric idèle classes. `Vanishes`
requires a locally constant cochain $a$ in the latter group such that
$$
  \bar u(d b(g,h))=a(g)\,g(a(h))/a(gh).
$$
`CharacterObstructionStatement` says that if this holds for every such
$b$, then the cokernel class of $u$ is trivial. By
`fixedC_eq_one_iff_extension`, this conclusion means that $\bar u$ extends
equivariantly to $Y_i$. The statement asks for separation by the connecting
homomorphism followed by evaluation. This module leaves that arithmetic
assertion as a hypothesis.

## Compatibility with refinement

`vanishes_of_one` evaluates an equivariant extension on $b$ to obtain $a$.
Trivializations multiply, so vanishing depends only on the cokernel class.
Suppose this class lifts from index $j$ and the inflation of $z$ equals
$g p-p$ there. Represent the lifted class by an idèle point $v$ using
`ideleC_surjective`. Its restriction represents the original class by
`downC_ideleC`. Choose $y\in Y_j$ above $p$. The cochain
$$
  d(g)=\operatorname{inc}_Y b(g)-(g y-y)
$$
takes values in $X_j$ and is locally constant since the action on $Y_j$
factors through a finite quotient. Its coboundary is
$\operatorname{inc}_X(d b)$. Thus $\bar v(d(g))$ trivializes the evaluated
boundary for the restricted point. This proves `vanishes_of_down`.

Finally, `cokernelDetection_of_obstruction` takes a representative of a
nonidentity class. The separation hypothesis gives a lift $b$ for which
vanishing fails. Its projection $z$ is continuous, and the preceding
argument excludes principality of its inflation at every index from which
the class lifts. This is `CokernelDetectionStatement`.
