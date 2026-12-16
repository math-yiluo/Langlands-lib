# Logarithmic lifts and evaluation of the finite Tate pairing

`Langlands.Endoscopy.LocalDuality.exponentialCup` proves
[`ExponentialCupStatement`](ExponentialCup.md) with its premise
[`Langlands.Tate.NormZeroCocycleStatement`](../../Cohomology/Tate/NormZeroCocycle.md).
The proof works with the dual cocycle on the left and the invariant of the
chosen class equal to $1/|G|$ modulo the integers.

## Lifting a fixed character

Write $E(w)=\exp(2\pi i w)$. The map `exponentialHom` packages $E$ as an
additive homomorphism into the group of complex units written additively.
Every unit $z$ has a preimage $\log(z)/(2\pi i)$. Both $E$ and the fixed
character $\kappa$ are linear over `IntegralScalar` since additive maps
preserve integer multiples. The lemma `exists_logLift` applies
`Module.projective_lifting_property` to this surjection and the free lattice
$D$. This gives an additive $L\colon D\to\mathbb C$ with $E\circ L=\kappa$.

By `Complex.exp_eq_one_iff`, two arguments of $E$ have the same value exactly
when their difference is integral. Invariance of $\kappa$ therefore gives
integers $b(g)(x)=L(g^{-1}x)-L(x)$. In `exists_boundary`, injectivity of
$\mathbb Z\to\mathbb C$ reduces additivity in $x$ to additivity of $L$ and
reduces the crossed equation to cancellation of the intermediate term
$L(g^{-1}x)$ in
$$
b(g)(x)+b(h)(g^{-1}x)=L(h^{-1}g^{-1}x)-L(x)=b(gh)(x).
$$

## Changing the one-cocycle

Now take any exponential boundary $b$ with lift $L$. Choose a lattice lift
$x$ of the torsion coinvariant $\xi$. By `IsTensorClassMap`, its norm is zero
and the explicit `normZeroCochain` $z_0$ represents $e(\xi)$. The norm-zero
premise supplies a two-cocycle $c_0$ equal to the evaluation cup with $z_0$,
with $[c_0]=n[a]$ for $n=-\sum_g b(g)(x)$.

For any other representative $z$, `H1π_eq_iff` gives a tensor $w$ such that
$z(h)-z_0(h)=hw-w$. Write $B_g=1\otimes b(g)$ for `contractRight` with
values in $A$. On pure tensors the crossed equation gives
$B_{gh}(gt)=B_g(gt)+g B_h(t)$, and `contract_mul` extends the identity by
additivity. Thus the cochain $k(g)=-B_g(gw)$ satisfies
$$
(dk)(g,h)=gk(h)-k(gh)+k(g)=B_g\bigl(g(hw-w)\bigr).
$$
`change_representative` takes $c=dk+c_0$. This is a two-cocycle whose value
is exactly $B_g(gz(h))$, and `H2π_eq_iff` gives $[c]=[c_0]$.

## Recovering the character

In `dualSum_eq`, reindexing by inversion and using the zero norm gives
$$
n=|G|L(x)-L\left(\sum_g g^{-1}x\right)=|G|L(x)
\quad\text{in }\mathbb C.
$$
The proof converts the lifted integer action on $H^2$ to ordinary integer
multiplication. Additivity of the invariant then gives
$\operatorname{inv}([c])=n/|G|\pmod{\mathbb Z}$. For every rational
representative $q$, `rationalClass_eq_zero_iff` shows that $q-n/|G|$ is an
integer. Hence `normalized_phase` gives $E(q)=E(n/|G|)=E(L(x))=\kappa(x)$.
By the definitions of `onCoinvariants` and `torsionRestriction`, the last
value is the required evaluation at $\xi$.
