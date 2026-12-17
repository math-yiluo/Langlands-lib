# Sign representatives for real cohomology of the fixed subgroup

`Langlands.Endoscopy.Real.realEllipticSplitting` proves `RealEllipticSplittingStatement`.
For a commutative group $X$ and an automorphism $\theta$, put
$T=\operatorname{Hom}(X,\mathbf C^\times)$ with $\sigma(t)(x)=\overline{t(x)}^{-1}$.
Each class in $H^1(\mathbf R,T^\theta)$ has a unique representative coming from a
$\theta$-invariant homomorphism $X\to\{\pm1\}$.

This calculation follows from the cocycle and boundary equations in
`RealEllipticSplittingStatement`. The application to the transfer factor is in the setting
of AGIKMS, Appendix E.1, pp. 195–197, especially (ECR), item (2)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The sign description here allows torsion in $X$ and arbitrary order for $\theta$.

## Uniqueness

The map from signs to classes is a homomorphism. To compute its kernel,
`EllipticSplitting.signClass_injective` uses `descend` to write a sign cocycle
of trivial class as $\delta b$ for some $b\in T$. At each $x$ the real part of
$b(x)\overline{b(x)}$ is $|b(x)|^2>0$, so the sign at $x$ must be $+1$.

## Existence

For a cocycle $t$, the equation $t\sigma(t)=1$ gives $t(x)=\overline{t(x)}$.
The homomorphism `magnitude` takes $z$ to $|z|$ viewed as a complex unit.
Since $|z|\overline{|z|}=z\bar z$, the lemma `normalized_sq` gives
$(z/|z|)^2=1$ when $z$ is real. Hence
$$
q(x)=\frac{t(x)}{|t(x)|}
$$
is a character with values in the image of $\mathbf Z^\times\hookrightarrow\mathbf C^\times$.
In `exists_signCycle` we choose a preimage at each $x$. Injectivity of the inclusion
transfers the identity and product laws of $q$ to these preimages. It also transfers
$\theta$-invariance, since $t(\theta x)=t(x)$. Thus $q$ is the image under `signCycle`
of a single invariant sign character.

To compare the classes, `magnitude_boundary` constructs the homomorphism
$z\mapsto\sqrt{|z|}$ on complex units using the positive real square root.
Multiplicativity follows from the product formulas for the norm and for square roots
of nonnegative reals. Composing with $t$ gives a point $b\in T$ satisfying
$$
\delta b(x)=b(x)\overline{b(x)}=|t(x)|=t(x)/q(x).
$$
Finally `signClass_surjective` takes a cocycle representative of any quotient class
and applies `class_eq` to this identity. That lemma handles descent of the ordinary
boundary to the fixed subgroup, so $q$ represents the given class.
