# Points of the global rigid band

`Langlands.Endoscopy.Rigid.Global.P` is the inverse limit of the point
groups dual to [the finite character modules](Characters.md). The source is
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.3 pp. 27–29, especially (3.7)–(3.9), and §3.5 p. 37, the definitions
of $M_i$, $P_i(R)$, $P(R)$ and $p_i$.

## Points in splitting coordinates

For a fixed family `ι` of embeddings of the algebraic closure of a number
field $F$ into the algebraic closures of its completions, let $M_i$ denote
`M ι i`. For any commutative ring $R$, `LevelPoints ι i R` is
$\operatorname{Hom}_{\mathbb Z}(M_i,R^\times)$. `LevelPoints.eval` evaluates
a point on an additive character argument, so that addition of characters
corresponds to multiplication of values. The group is discrete, and is
finite for a domain $R$ since $M_i$ is finite and values are roots of unity.
`LevelPoints.transition` precomposes with `inflate`. The identity and
composition formulas follow from evaluating on a representative of the
finite Galois quotient and from `inflate_trans`, respectively.

This model gives geometric points at $R=\bar F$ and makes sense also for
$R=\bar F\otimes_F\mathbb A_F$ in §3.5. The formula uses split coordinates.
Over a nonsplitting field, computing rational points of the descended group
would require imposing the descent condition on the geometric points.

`bandSubgroup` takes the subgroup of compatible families in the product
over all finite indices. `P ι R` is its carrier. `proj` gives the continuous
homomorphisms $p_i$, with `proj_transition` expressing compatibility. The
topology is the subspace topology from the product. `bandSubgroup_closed`
writes the compatibility condition as an intersection of closed equalizers.
Consequently `P ι R` is compact for a domain $R$, and is Hausdorff and
totally disconnected as a subspace of a product of discrete spaces.

## Galois action

For $R=\bar F$, `LevelPoints.smul_eval` gives the action

$$
(\sigma x)(\phi)=\sigma\big(x(\sigma^{-1}\phi)\big).
$$

`LevelPoints.transition_smul` follows by equivariance of inflation.
Continuity at each level follows from openness of point stabilizers. The
stabilizer of $x$ contains the intersection of the open normal subgroup of
the level with the finitely many open stabilizers of the values $x(\phi)$.
The subgroup of the level acts trivially on all $\phi$ since the translation
action factors through its quotient. On the inverse limit the action is
coordinatewise (`proj_smul`), and continuity follows by composing each
projection with the finite-level action.

## Restriction to a tower

`Tower` is an increasing sequence of indices covering every index, including
the divisibility condition on exponents. The fixed embeddings give compatible
lifts. The covering condition is the cofinality used when taking a diagonal
sequence of levels in (3.9) and §3.5. For any such sequence `Tower.restrict`
gives a topological group isomorphism from `P ι R` to the inverse limit on
the sequence. Its inverse evaluates at each index by projecting from any
larger stage. `Tower.atIndex_eq` proves independence of this choice by
comparing the two stages in the linear order and using `transition_trans`.
Each coordinate of the inverse is a projection followed by a map of discrete
groups, hence continuous.

This comparison applies to any cofinal tower, including ones satisfying
Conditions 3.3.1. The module does not construct an arithmetically admissible
tower or specify a distinguished cohomology class.
