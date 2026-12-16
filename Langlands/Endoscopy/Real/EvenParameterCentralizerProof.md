# The determinant sequence for an even orthogonal parameter

`Langlands.Endoscopy.Real.evenParameterCentralizer` proves
[`EvenParameterCentralizerStatement`](EvenParameterCentralizerStatement.md).
Let $\rho:\Gamma\to O$ be the supplied orthogonal representation over a
field $F$ of characteristic zero. Write $C=Z_O(\rho)$, $K=Z_{SO}(\rho)$,
$e=\mathrm{epsilon}$ and $q=\mathrm{parameterComponent}(\rho)$. The
sequence

$$
1\longrightarrow K\longrightarrow C\xrightarrow{q}\mathbb Z^\times
$$

is exact at $C$. The last map is onto precisely when $e\rho e^{-1}$ is
$SO$-conjugate to $\rho$. These assertions allow $\rho$ to take values in
both components of $O$.

## The kernel and the negative fibre

By [`assemble_bijective`](../Classical/EvenOrthogonalComponentProof.md),
each $g\in C$ has a unique preimage under the multiplication map from
$SO\rtimes\mathbb Z^\times$ to $O$. Its second coordinate is $q(g)$.
Applying `det_assemble` to this preimage gives $\det(g)=q(g)$ in $F$.
The matrix determinant agrees with the field value of the determinant
unit. Injectivity of the integer cast and `Units.ext` therefore give
$q(g)=s$ exactly when the matrix determinant is the image of $s$.
For $s=1$ this is membership in $SO$. In `parameter_kernel` the two
maps between $K$ and $\ker q$ retain the same isometry and exchange the
order in which its two membership conditions are supplied. Consequently
they preserve multiplication and are inverse by definition.

For $s=-1$, `component_decomposition` gives $g=he$ with $h\in SO$, and
conversely every such product has determinant $-1$. For each $x\in\Gamma$,

$$
\rho(x)he=he\rho(x)
\quad\Longleftrightarrow\quad
h\bigl(e\rho(x)e^{-1}\bigr)h^{-1}=\rho(x).
$$

Thus a lift of $-1$ in $C$ provides the conjugating element $h$, and a
witness $h$ to stability gives the lift $he$. This proves the equivalence
with surjectivity since $1$ lifts to the identity and the two signs exhaust
$\mathbb Z^\times$.

## Finiteness and character extension

Suppose $K$ is finite. The kernel equivalence gives finiteness of $\ker q$,
and the range lies in the finite group $\mathbb Z^\times$. Hence $C$ is
finite by `MonoidHom.finite_iff_finite_ker_range`, even without stability.
The [Cayley argument](FiniteIsometryCentralizerProof.md) in
`finiteIsometryCentralizer` applies to `form m d` and `Set.range ρ`.
Their isometry centralizer is exactly $C$, so $C$ is commutative and
$g^2=1$ for every $g\in C$.

Now assume stability as well. Equip $C$ locally with the commutative
group structure given by this proof and its existing group operations.
Surjectivity of $q$ and `Fintype.card_units_int` give the remaining inputs to
[`componentCharacterExtension`](ComponentCharacterExtensionProof.md).
It extends every character $\eta:\ker q\to\mathbb C^\times$ to $C$.
For any two extensions $\tau,\sigma$, there is a unique character $\chi$ of
$\mathbb Z^\times$ such that $\sigma=(\chi\circ q)\tau$.

This proves the centralizer comparison for a supplied orthogonal image
motivated by Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument there passes to component groups for the extension step.
Here the Cayley argument uses finiteness of $K$ itself. Applying the
result to packet labels requires their identification with characters
of the kernel.
