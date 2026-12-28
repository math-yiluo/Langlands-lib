# Meromorphic continuation of the Weyl product

`MeromorphicWeylProductStatement` is the analytic continuation step for Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2. The operators use the factorization of §A.6. This derived statement separates the identity on the imaginary axis from its continuation in all complex parameters. The axis identity is an input to this step. The argument by clearing denominators is related to `CoTempered.MainDiagram.Mixed.Cleared.eq_of_imaginary`.

## Data

Let $a:D\to E$, $b:E\to F$, $x:D\to F$ be lifts and $p$ a `LiftProduct a b x`. Write $s\in\mathbb C^\iota$ for a finite tuple of complex parameters, $\sigma_s$ for a family of inducing representations of the Levi of $D$, and $\tau_s=a\sigma_s$. Let $S$ contain $D$ and the pullbacks by $a,x$, and let $T$ contain $E$ and the pullback by $b$.

Suppose all three representatives belong to a subgroup $K$. Assume all sections at each parameter have $K$-flat extensions at the sources $(D,\sigma)$ and $(E,\tau)$, and $G=E.P\,K=F.P\,K$ at the targets. Let $J,J'$ be meromorphic same-Levi families on $S,T$ in the sense of `SameLeviFamily.MeromorphicOn`. This gives a common analytic denominator for every flat input to each fixed entry. Define the pointwise quotients

$$R_s=r_s^{-1}J_s,\qquad R'_s=(r'_s)^{-1}J'_s.$$

For each of the three entries used by the lifts, assume the inverse normalizer has an analytic numerator and an analytic denominator that is nonzero somewhere, with equality to the fraction off the zero set. Let $\kappa_1,\kappa_2,\kappa$ be analytic Weyl scalars on the entire space. Write $N_y(A,c)$ for the normalized operator of lift $y$ with same-Levi family $A$ and scalar $c$, at the indicated inducing representation.

## Implication

Fix an analytic function $e$ nonzero somewhere. At every purely imaginary $s$ with $e(s)\ne 0$, suppose both normalized values exist in the sense of `SameLeviFamily.IsNormalizedValue` and the chosen values $A_s,B_s$ satisfy

$$
 N_x(A_s,\kappa(s))=I_F(p.\mathrm{cast}\,\sigma_s)\circ
 N_b(B_s,\kappa_2(s))\circ N_a(A_s,\kappa_1(s)).
$$

The second operator acts on sections induced from $\tau_s$. The map on the left of the composite identifies the final actions by the identity on the inducing space. One may take $e=1$ when the regular product holds on the entire imaginary axis.

Then there is a dense open subset of the complex parameter space where the same identity holds as an equality of intertwining maps with $R_s,R'_s$ in place of $A_s,B_s$. This is the meaning of equality of meromorphic families used in `SameLeviContinuation`. It gives no pointwise quotient formula at a pole. In particular the statement never treats a fallback zero in `normalizedValue` as an analytic continuation.
