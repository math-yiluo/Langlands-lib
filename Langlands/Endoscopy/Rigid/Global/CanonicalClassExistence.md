# Correcting a levelwise adelic comparison

This module implements the existence argument in T. Kaletha, *Global
rigid inner forms and multiplicities of discrete automorphic
representations* (2018), `kaletha-global-rigid-inner-forms-2018`, §3.5,
Proposition 3.5.2, particularly the correction after Lemma 3.5.3 (PDF
SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`).
The construction uses the difference map on cochains to carry out the
correction by the first derived inverse limit.

## Lifting the comparison

Let $c$ be a continuous normalized global band cocycle and $d$ a cocycle
of the inverse-limit adelic complex on an admissible tower. Suppose the
principal adelic image of $c$ and $d$ agree in every stage quotient.
`BandCocycle.exists_adjust_adelic` assumes `LimOneSurjectivityStatement`
and constructs a continuous normalized global cocycle $c'$ having all
the same finite classes as $c$ and adelic class equal to $[d]$ in the
quotient of the **inverse-limit complex**.

Choose changes $w_n=(t_n,u_n)$ from the principal image at stage $n$ to
$d_n$. Write $p$ for each transition to the preceding stage, and $j$ for
the principal embedding into the first torus. `AdelicComplex.Change.project`
sends $w_{n+1}$ to a change with the same endpoints as $w_n$. Dividing
the two change equations coordinatewise cancels both endpoints, so
`AdelicLevel.Change.ratio` gives a total one-cocycle $L_n=w_n/pw_{n+1}$.
By the assumed surjectivity there are global crossed homomorphisms
$z_n$ and adelic total one-cocycles $E_n$ satisfying
$$
 L_n=(jz_n,1) E_n / pE_{n+1}.
$$
By [CompatibleAdjustment](CompatibleAdjustment.md) choose normalized
continuous global one-cochains $b_n$ with $p b_{n+1}=z_n b_n$ and a
global cocycle $c'$ whose projections are $(\delta b_n)c_n$. Thus
$[c'_n]=[c_n]$ by `LevelCocycle.adjust_toClass`. Every finite index is
covered by a tower stage, so projecting these equalities gives equality
of the finite images at every index.

The new change at stage $n$ is
$$
 w'_n=(j b_n,1) w_n / E_n.
$$
`AdelicLevel.Change.ofAdjustment` compares the adjusted principal image
with the old one. Composing with $w_n$ and dividing by the total
one-cocycle $E_n$ therefore gives the required endpoints. Substitution
of the two defect equations gives $p w'_{n+1}=w'_n$ in **both**
coordinates. `AdelicComplex.Change.ofSteps` uses induction on the order
relation to extend this to every transition. This single change gives
the claimed equality in `AdelicComplex.H2`.

## Existence with arithmetic hypotheses

`Tower.exists_canonical_of_comparison` assumes `FiniteTransitionStatement`,
`FiniteAdelicComparisonStatement` and `LimOneSurjectivityStatement`.
The first hypothesis and the real fundamental class comparison give an
initial global class with the prescribed finite images. Choose a
representative and a canonical family of local extensions by
`LocalExtensions.exists_canonical` and `canonicalExtensionExistence`.
Apply the second hypothesis to each stage to compare the principal image
with the projection of the Shapiro cocycle of this family. The lifting
argument then gives a class satisfying both conditions in
`BandH2.IsCanonical`. This proves the implication from the three
hypotheses and does not establish those hypotheses or uniqueness.
