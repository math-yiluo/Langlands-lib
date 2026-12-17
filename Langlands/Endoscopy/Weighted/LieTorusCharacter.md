# Character on the cohomology of a centralizer torus

Let $T$ be a torus over a nonarchimedean local field $F$, $K$ a separable
closure and $s$ a Galois-fixed point of the dual torus. We use the convention
of Kottwitz (5.1) for a transporter $g$ acting on the base point to give the
point of evaluation. Its class uses $g^{-1}\sigma(g)$. The character
`lieTorusCharacter` on $H^1(F,T)$ is the inverse of the local torus pairing
with the component of $s$. This specifies the character independently of
the choice of base value of a transfer factor. It does not select the
endoscopic element $s$.

The definition uses [torus duality](../LocalDuality/TorusDualityProof.md).
`lieTorusCharacter_eq_iff` identifies the value $v$ by the cup product
condition `HasTorusValue` with value $v^{-1}$.

## Computation over a splitting field

Take a finite Galois splitting field $E/F$ inside $K$ with group $G$, a
2-cocycle $a$ of the local fundamental class (invariant $1/[E:F]$), and
$x\in X_*(T_E)$ with $\sum_{g\in G}gx=0$. Suppose a locally constant
cocycle $c$ is the inflation, after evaluation in $T(E)$, of
\[
  g\longmapsto \sum_{t\in G} a(g,t)\otimes gt x .
\]
Then `lieTorusCharacter_normZero` gives the character on $[c]$ as
$s(x_K)^{-1}$, with $x_K$ the extension to $K$.

Indeed, the class of $x$ in the coinvariants is killed by $|G|$. The
finite tensor isomorphism sends this torsion class to the class of the
displayed cochain. Restriction of $s$ to the finite lattice is invariant
because every element of $G$ lifts to the absolute Galois group. The
exponential boundary and cup product computation for that restriction give
$s(x_K)$ before inversion. The splitting-field comparison identifies the
inflated class with $[c]$ by pointwise equality of cocycles.

## Source

The inverse character convention is from R. E. Kottwitz, *Transfer factors
for Lie algebras*, §§5.2, 5.5–5.9, pp. 135–137, especially (5.1),
`kottwitz-transfer-lie-1999-pdf`, SHA-256
`061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
The formula for the inflated cocycle is derived from the Library's
[finite tensor class map](../LocalDuality/FiniteTensor.md) and
[exponential cup calculation](../LocalDuality/ExponentialCup.md).
