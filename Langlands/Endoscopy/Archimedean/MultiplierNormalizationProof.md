# A single shift for the whole family

`multiplierNormalization` proves `MultiplierNormalizationStatement`. It
implements the change of character in Mœglin–Waldspurger IV.1.6 using the
fixed split coordinates of IV.1.2 as formulated in `MultiplierNormalization`.

Write $A$ for `fixedSplit R B`. To see why the height gives a homeomorphism,
first take the subset of the split Lie algebra consisting of those $Y$ for
which $\exp Y$ commutes with every group element and is fixed by every
$B.\mathrm{ad}(\gamma)$. Each condition is closed by continuity and the
Hausdorff property. This subset of a finite-dimensional real vector space
is therefore $\sigma$-compact, and its exponential image is precisely $A$.
The real coordinate map $e\colon A\to\mathbb R^n$ is a continuous group
homomorphism. Reality of the height and `SplitCoordinates` give bijectivity.
The open mapping theorem for a surjective continuous homomorphism from a
$\sigma$-compact group onto a Hausdorff Baire group makes $e$ open.

Let $\chi$ be the group character of $C$. The function $\chi\circ e^{-1}$
is continuous and takes addition to multiplication. By
`RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add` it is
$\exp L$ for a real-linear functional $L$ with complex values. The unit norm
of the multiplier factors implies $|\chi|=1$ by `Multiplier.unitary_char`.
Taking norms now gives $\operatorname{Re} L=0$. Evaluating $L$ on the
standard basis gives an imaginary vector $z$, and expansion in that basis
shows that $\chi(a)=\exp\langle z,H(a)\rangle$ for all $a\in A$.
`Height.SplitCoordinates.character_inj` gives uniqueness already from this
identity.

Dividing $C$ by the height multiplier for $z$ produces a unitary multiplier
$D$ trivial on $A$ in its group character. Thus `NormalizerLift.modify_zero_iff`
applies to every lift. For the equality of families, put
$E_t(y)=\exp\langle t,y\rangle$. The identity
$$
cE_t(y)=E_{t+z}(y)\bigl(cE_z(y)^{-1}\bigr)
$$
follows from addition of exponents and nonvanishing. Apply it once to
the group character with the group height and once to the multiplier
factor with the space height at the point of the lift. These two equalities
are the hypotheses of `NormalizerLift.modify_modify_eq`, giving the equality
of the modified lifts for each $t$ with the same $z$.
