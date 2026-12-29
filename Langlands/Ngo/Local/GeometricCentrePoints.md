# Central points in an identified root datum

`Langlands.Ngo.Local.exists_geometric_centre` extends the argument of
[`pinnedCentrePoints`](PinnedCentrePointsProof.md) to any commutative
$k$-algebra $A$ and any identification $e$ of the pinned root datum with
the underlying root datum of $D$. Write $T$ for the pinned torus,
$i_T:T\to G$ for its inclusion and $z:Z\to G$ for a representative of
the scheme-theoretic centre. Let $e_X:X^*(T)\to D.X$ be `e.weightEquiv`
and let $q:D.X\to D.X/Q(D)$ be the quotient by the integral root span.

For $\psi:D.X/Q(D)\to A^\times$ a character, `realize_values` uses
`characterLattice.pointCharacters_bijective` for the split torus on
$\operatorname{Spec} A$. The two descriptions of points of $\mathbb G_m$
identify the resulting values with units of $A$. This gives $t_\psi\in T(A)$
with

$$
m(t_\psi)=\psi(q(e_X(m))) \qquad (m\in X^*(T)).
$$

Since $e_X$ sends each root to a root, every root has value one.
`vanishing_roots` translates these equalities to the condition of
[`splitRootKernelCenter`](../../GroupScheme/Reductive/SplitRootKernelCenterProof.md).
Thus $i_T(t_\psi)$ is central and lifts to a point $s(\psi)$ of $Z(A)$.

To prove surjectivity, start with $x\in Z(A)$. The same root kernel theorem
writes $z(x)=i_T(t)$ with all roots trivial at $t$. The character
$m'\mapsto e_X^{-1}(m')(t)$ kills $Q(D)$ because `e.indexEquiv` is surjective
on root indices. `Submodule.liftQ` gives a character $\psi$ of the quotient.
Now $t_\psi$ and $t$ agree on every character, so `ext_of_isSplitTorus`
identifies them. Cancelling the monomorphism $z$ gives $s(\psi)=x$.
