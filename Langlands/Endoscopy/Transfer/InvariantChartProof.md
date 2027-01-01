# Gluing ordinary small exponential charts in all bases

`Langlands.Endoscopy.Transfer.Exponential.invariantChart` proves
`InvariantChartStatement`. The group is affine and locally of finite type over
a nonarchimedean local field $F$ of characteristic zero. The proof constructs
the homeomorphism in `Chart` with the prescribed graph and conjugation laws.

## Changing coordinates

Choose a closed embedding $\rho$ into $\mathrm{GL}_n$ whose entries generate
the coordinate algebra, by `GroupScheme.Lie.exists_generating_representation`.
Write $d$ for its differential and $r$ for the underlying rational matrix map.
For $u\in\mathrm{GL}_n(F)$ put $C_u(A)=uAu^{-1}$. Composing $\rho$ with the
corresponding inner automorphism preserves the closed embedding property. Its
matrix entries on the universal point are sums of multiples of the original
entries by base-field scalars. Applying this inclusion of generated algebras
again with the inverse conjugator proves generation for the new representation.
The rational matrix and the differential become $C_u\circ r$ and $C_u\circ d$.
For the latter claim the proof applies `Intertwines.tangentMatrix` to the
intertwiner $u$.

## The two neighborhoods

Use the entrywise supremum norm on matrices. The residue prime $p$ supplies a
positive radius $R<1$ with $R^{p-1}=|p|$. By `LocalExp.factorial_bound` this
ensures $R^{m-1}\leq |m!|$ for $m\geq 1$. Choose $t\in F$ with
$0<|t|<R$ and set
\[
 U=\{X : \exists u,\ \|C_u(dX)\|\leq |t|\},\qquad
 V=\{g : \exists u,\ \|C_u(r(g)-1)\|\leq |t|\}.
\]
The matrix condition on $A$ is the integral conjugacy condition for $t^{-1}A$,
entry by entry. Thus `integralConjugacy` gives clopenness, which pulls back by
the continuous maps $d$ and $r-1$. Zero belongs to $U$. The differential of an
adjoint translate is conjugate to the differential of the original vector by
`MatrixRepresentation.tangentMatrix_conjugation`, so $U$ is invariant.

## Compatibility and gluing

For each $u$, `LieKernel.AmbientExponentialProof.exists_chart` gives an open
partial homeomorphism $e_u$ on the larger ball $\|C_u(dX)\|<R$ with target
$\|C_u(r(g)-1)\|<R$. Its graph satisfies `IsLieExponential` and
$C_u(r(e_u X))=\exp(C_u(dX))$. By `norm_exp_sub_one` the two norms agree for
corresponding points. Consequently every member of $U$ has an image in $V$
under some chart, and every member of $V$ has a preimage in $U$ under some
chart.

The graph determines the image uniquely. Indeed the exponential series in
$\rho$ has a unique sum and the generating entries distinguish rational points.
In the opposite direction, suppose $e_u X=g$. Apply `LocalExp.exp_scaled_limit`
in the changed basis and conjugate the limit back to obtain
\[
 \lim_{m\to\infty} (p^m)^{-1}\big(r(g)^{p^m}-1\big)=dX.
\]
The sequence depends only on $g$. Uniqueness of its limit and injectivity of
$d$ therefore identify any two preimages, including preimages from different
bases.

The lemma `glue` chooses a chart at each point on each side. Compatibility
makes the resulting maps inverse. On the subtypes they locally agree with the
larger open partial homeomorphisms and their inverses, which proves continuity
of both maps. The graph holds pointwise, and the matrix exponential of zero
gives the identity. Finally `exponentialNaturality` transports the graph under
conjugation by $g^{-1}$. Uniqueness of the image gives the required right
conjugation convention $g^{-1}\exp(X)g=\exp(g^{-1}\cdot X)$.
