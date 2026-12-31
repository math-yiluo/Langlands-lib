# Exponential curves and scaling by squares

For an affine group scheme of finite type over a nonarchimedean local field $F$ of characteristic zero, let $(h,e,f)$ be an $\mathfrak{sl}_2$-triple in its rational Lie algebra. The module constructs a continuous curve $E(t)=\exp(te)$ of rational points. It then uses this curve and the analogous $U(t)=\exp(tf)$ for the triple $(-h,f,e)$ to realize scaling of $e$ by any nonzero square.

## Nilpotence and continuity

In a finite-dimensional associative algebra, $[H,Y]=2Y$ implies $[H,Y^n]=2nY^n$. If all powers were nonzero, the commutator operator would have infinitely many eigenvalues. This proves `nilpotent_of_weight`. Applying it to the differential of each matrix representation and using Cayley–Hamilton shows that the differential at $te$ has vanishing $n$th power in dimension $n$.

`exponential_curve` applies the existence and uniqueness theorem for `IsLieExponential` in `Langlands.Endoscopy.Weighted.RaoExponentialProof` at every parameter. It gives $E(0)=1$. In a closed linear embedding the exponential series equals the finite polynomial `uexp`. The negative parameter gives the inverse matrix by the finite exponential identity, hence $E(-t)=E(t)^{-1}$ by injectivity. Both the matrix and inverse matrix vary continuously, which gives continuity in the group of units and then on rational points by the embedding.

## Adjoint action

`inner_action` identifies the differential of the inner automorphism with the rational adjoint action. Using finite Lie coordinates, `exponential_ad` compares powers of the differential of the adjoint representation with powers of $\operatorname{ad}(te)$. It uses `uexp_extend` from `SpecializationTriple` to compare the two finite sums at a common bound. The weight argument gives nilpotence for this endomorphism as well.

On the triple the third power of $\operatorname{ad}(te)$ vanishes. The bracket relations and the first three exponential terms give

$$
E(t)\cdot e=e,\qquad E(t)\cdot h=h-2te,\qquad E(t)\cdot f=f+th-t^2e.
$$

## Rational conjugating elements

For $t\ne 0$, applying the formulas for both triples gives `exchange`, namely

$$
(E(t)U(-t^{-1}))\cdot e=-t^{-2} f.
$$

The first exchange with parameter $1$ sends $e$ to $-f$. The exchange for the reversed triple with parameter $t^{-1}$ sends $f$ to $-t^2e$. Their composite thus sends $e$ to $t^2e$. If a group scheme automorphism fixes $e$ and $f$ on the Lie algebra, naturality and uniqueness of `IsLieExponential` show that it fixes each factor of this product on rational points. This proves `scale` with the extra fixed-point condition needed for twisted conjugation.
