# Krull dimension of the coordinate ring of a Bernstein component

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinDimensionStatement`
uses an actual standard cuspidal datum $(M_I,\rho)$ of a connected reductive
group over a nonarchimedean local field. The structural assumptions are those
of `BernsteinComponentVarietyStatement`, including the affine and local finite
type hypotheses and local compactness and the nonarchimedean group property
for the ambient rational point group with its evaluation topology.

Let $X$ be the full unramified character group of the inducing Levi scheme.
Two points $\omega,\omega'$ are associated if an ambient rational conjugacy
of the embedded Levi with itself identifies $\rho\otimes\omega$ with the
pullback of $\rho\otimes\omega'$. The statement asks for a complex subalgebra
of the functions on $X$ consisting **exactly** of the regular functions
constant on these association classes, with Krull dimension

$$
 \operatorname{rank} T - |I|=\texttt{rationalBernsteinDegree}\ T\ |I|.
$$

Here $T$ is the maximal split torus in the standard family. The equality of
sets in the statement determines the subalgebra uniquely. It is the same
invariant algebra as in `BernsteinComponentVarietyStatement`. In particular,
the dimension to be computed is that of the quotient chart, including any
stabilizer of the cuspidal representation. This file states the dimension
formula without proof.

## Origin

Bernstein, *Representations of p-adic Groups*, notes by Rumelhart, §5.1,
Theorem 31, p. 100 and proof pp. 101–102 (`bernstein-rumelhart-1992-representations`),
uses the dimension of the component and passes to the unramified parameters
of the cuspidal Levi. The chart follows Renard, *Représentations des groupes
réductifs p-adiques*, 9 July 2026 version, VI.7.1, printed pp. 180–181
(`renard-2026-representations-groupes-reductifs-padiques`). The formula ties
this chart to the support-size calculation in `BernsteinDegree`.
