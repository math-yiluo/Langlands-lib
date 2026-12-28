# Compatible changes of finite global cocycles

This module implements the cochain construction for the first derived
inverse limit term in the opening exact sequence of T. Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations* (2018), §3.5 p. 36, and its use in the last paragraph
of the proof of Proposition 3.5.2. It uses the same discrete finite
points and inverse limit topology as [FiniteLift](FiniteLift.md).

Let $q_n:P_{n+1}(\bar F)\to P_n(\bar F)$ be the transition. Given a
sequence of continuous normalized one-cochains $z_n$, the theorem
`Tower.exists_cochains_of_defect` constructs normalized continuous
one-cochains $b_n$ with $q_n(b_{n+1})=z_n b_n$. Start with $b_0=1$.
A set-theoretic section $r_n$ of $q_n$ exists by surjectivity on geometric
points. Use $b_{n+1}(\sigma)=r_n(z_n(\sigma)b_n(\sigma))/r_n(1)$.
It is continuous because the coefficient groups are discrete, and the
division by $r_n(1)$ ensures normalization without changing the projection.

`Tower.assembleCocycle` assembles an arbitrary family of normalized
continuous two-cocycles compatible under the successor maps. Induction
and transitivity give compatibility at every pair of stages. For each
pair of Galois elements, the family of cocycle values then determines
one band point via `Tower.restrict`. The cocycle identity and normalization
are checked by projection, and each coordinate map is continuous.
`Tower.finiteImage_assembleCocycle` computes the projections of the result.

For `BandCocycle.exists_adjust_of_cocycle_defect`, the $z_n$ are crossed
homomorphisms. They take $1$ to $1$ and have trivial coboundary. Given a
global cocycle $c$, multiply its finite projection $c_n$ by the coboundary
of $b_n$ using `LevelCocycle.adjust`. The adjusted cocycles are compatible:
$q_n(db_{n+1})=d(z_n b_n)=db_n$. Assemble them into a continuous cocycle.
The adjusted finite classes agree with the original ones by
`LevelCocycle.adjust_toClass`. The cochains $b_n$ themselves need not be
compatible, so this construction does not identify the two global classes.
