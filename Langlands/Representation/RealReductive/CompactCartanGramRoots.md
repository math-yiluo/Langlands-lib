# Root vectors and Hermitian adjoints

For a compact Cartan and a positive system, `exists_gramRootFamily` supplies nonzero root vectors $E_\alpha$ with

$$
[-\overline{E_\alpha},E_\alpha] = -i a_\alpha \otimes H_\alpha,
\qquad \varepsilon_\alpha a_\alpha>0.
$$

Here $H_\alpha$ is `corootVector`, the trace dual with the negative trace convention, and $\varepsilon_\alpha$ is `vermaRootSign`. This internal construction determines the signs in the Gram recursion for the invariant Hermitian form.

Take $E_\alpha=1\otimes X+i\otimes Y$ from a real root plane in `CompactCartanRootPlane`. The rotation equations give the complex eigenvalue, and taking the real coefficient detects that $E_\alpha$ is nonzero. Expanding the bracket gives $a_\alpha=2B(X,X)$ for the trace form $B$. The form is negative on nonzero compact vectors and positive on nonzero symmetric vectors.

Root multiplicity one gives the spanning assertions for $E_\alpha$ and $-\overline{E_\alpha}$ in the two opposite root spaces. A nonzero mixed bracket belongs to the space for the difference of the two roots, which is positive or negative. Thus `IsGramRootFamily.mixed` expresses every mixed bracket as a scalar multiple of a raising or lowering vector, allowing zero as the scalar.
