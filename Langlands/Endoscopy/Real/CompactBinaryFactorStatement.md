# The absolute factor on a compact binary torus

Consider the real norm-one torus with $b$ acting by inversion. This is the nonsplit binary case of the real comparison in AGIKMS, Appendix E.1 (`agikms-2410-13504-v3-pdf`). The normalization here is the single-coset factor $\Delta_{\mathrm{KS}}$ in Kaletha, *On the local Langlands conjectures for disconnected groups*, (4.9.2) and (4.10.1), with the perfect pairing of §5.2, (5.2.1) for $Z=1$ (`kaletha-disconnected-2210-02519-v2`). The two signs of the pure twist are retained.

## Specializing the formula

The fixed subgroup in the dual torus is $\{1,-1\}$ with trivial identity component by `CompactBinary.Dual.fixed_component`. The connected endoscopic group is the point. The source is a torus, so its simply connected derived group is trivial and the twisted splitting invariant contributes one. The module computes the differential of conjugation on the open complex coordinate. Since $txt^{-1}=x$, any character occurring on a nonzero adjoint vector is trivial. Thus the root products in $\Delta_{\mathrm{II}}$ and $\Delta_{\mathrm{IV}}$ are empty. It also checks that the invariant part of the complexified character lattice is zero by solving $-x=x$. The endoscopic character lattice is zero too, so the virtual representation in the epsilon factor is zero.

Accordingly `CompactBinary.absolute` **defines the specialized formula** on a geometric pair $(z,t)$ and a dual class $k$ by
$$
\Delta_P(z,t;k)=P(\operatorname{inv}(z,t),k)^{-1}.
$$
This is the reciprocal of the new third factor. The reduction above explains this definition. The module does not construct general epsilon factors, splitting invariants or the general comparison with the Kottwitz–Shelstad pairing.

## Two sign groups

The geometric class `invariant` uses the pair consisting of the sign $z$ and the circle point $t$ in `EllipticCohomology`. Inversion of the cocycle in (4.4.1) fixes these signs. The module proves that the class equals `twistClass z`, independent of $t$, by removing that coordinate with a circle square root. The geometric classification in `RealEllipticCohomologyStatement` implies that `twistClass` is bijective, since there are no other coordinates. Dually, `CompactBinaryDualStatement` gives the sign coordinate $\operatorname{sign}(k)$ on the dual group. Reduction by the identity component of the fixed points does nothing here.

`Pairing` is a bicharacter on the two quotients with values in $\mathbb C^\times$. The condition `Perfect` requires that the two maps into the opposite character groups be bijective. This algebraic formulation suffices for finite sign groups. The module proves that evaluation at $-1$ identifies the characters of $\mathbb Z^\times$ with the two-torsion in $\mathbb C^\times$. The two possible images are realized by the trivial character and the inclusion of the signs.

`CompactBinaryFactorStatement` asserts that there is a unique perfect bicharacter and that for every such $P$,
$$
\Delta_P(z,t;k)=
\begin{cases}
1 & z=1,\\
\operatorname{sign}(k) & z=-1.
\end{cases}
$$
The module proves `absolute_trivial` for every bicharacter without requiring perfection. Multiplicativity in $k$ follows from the character law.

## Orthogonal realization

`fullClass` uses the unique connected coordinate of an element of the full orthogonal centralizer with component $-1$. Assuming `CompactBinaryDualStatement`, the module proves independence of the multiplicative chart. Indeed the two signs have the same image in the dual special group by the formula for `aZero_sign`. Thus they are simultaneously one or simultaneously minus one.

Assuming both statements, `CompactBinaryFactorStatement.negative` computes the nontrivial twist for a stable section. If $h$ conjugates the parameter to the splitting, the factor in the dual torus chart followed by the reflection equals the full centralizer element conjugated by $h$. The proof applies the sign formula, computes conjugation in the semidirect product and transports it by `assemble` to the full orthogonal group.
