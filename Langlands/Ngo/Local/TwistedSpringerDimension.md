# Dimensions on a twisted geometric disc

`TwistedSpringerDimensionStatement` expresses the dimension comparison
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7, printed
pp. 46–47, in the coordinates of a frame of the twisting torsor.

Fix a split pinning `p` over a finite field $k$ and a twisted Kostant
pair for it. Assume `GoodCharacteristic k p.base` as in §1.1 and the
opening of §3 (printed pp. 8 and 38). This means that
$\operatorname{char}(k)>2h$, where $h$ is one plus the greatest root
height for a nonempty root system and zero for a torus.

The disc has residue field an algebraically closed algebraic extension
of $k$. The parameter must be regular semisimple on
the puncture. Its value at the closed point can be singular.

The frame `ρ.discFrame r` determines a split parameter $d$. Write
$\delta$ for the Lie defect of its cameral algebra. The statement
includes finiteness of this algebra, existence of a cameral lift and
the formula of Proposition 3.7.5 for every lift $x$,

$$
2\delta + c(x) = \operatorname{ord}(\mathfrak D(d)).
$$

Here $c(x)$ is the toral codimension computed from the free Weyl
orbit. Both the twisted local Picard group and the regular Springer
fibre have presentations with finite type stages and dimension
$\delta$ in every presentation. The full twisted fibre $M$ admits
projective stages. If $n$ measures the nonregular complement by monic
integral affine families, then in every presentation

$$
\dim M = \max(\delta,n).
$$

These comparisons use the split coordinates for the calculation of the
invariants. The three functors whose dimensions occur are defined
directly by the twisted Kostant pair.

The last implication isolates the split form of Proposition 3.7.1 as
`NonregularDimensionDropStatement`. Given that inequality, one has
$n < \dim M = \delta$ and, when $\dim M=0$, the regular inclusion is
bijective on all test algebras as in Corollary 3.7.2. The maximum
formula alone does not imply the strict inequality.
