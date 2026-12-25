# The relative sign at the nonidentity dual point

`Langlands.Endoscopy.EllipticSL2.kappaStatement` proves
[KappaStatement](Kappa.md): T. Kaletha, *Lectures on the Stable Trace
Formula with Emphasis on SL₂*, Example 3.4, (3.5.1), Proposition 3.28 and
Example 3.37, pp. 61, 69–70 and 74–75 (`singapore-endoscopy-beyond-2024`,
PDF pp. 74, 82–83 and 87–88, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $d$ be a nonsquare in $F$, $E=F(\eta)$ with $\eta^2=d$, and $T$ the
norm-one torus of $E/F$. Fix an embedding $\tau:E\hookrightarrow K$ and let
$s=-1$ be the [nonidentity fixed dual point](../LocalDuality/QuadraticKappa.md).
For $z=a+b\eta$ of norm one with $b\ne0$ and every $\delta\in\mathrm{SL}_2(F)$
of trace $2a$, the statement asks that the pairing with $s$ has exactly the
value $\operatorname{classSign}(z,\delta)=\kappa_{E/F}(\delta_{12}/b)$ at the
class of every geometric transporter from $M_d(z)$ to $\delta$.

The proof is the conjunction of two theorems, one for each case of the
statement:

- Over a nonarchimedean local field $F$ of characteristic zero, with any
  separable closure $K$ and any embedding $\tau$, the first conjunct is
  `readsClassSign_tate τ` in [TateIntegral](TateIntegral.md). The torus of
  the statement is the norm kernel of the Weil restriction of
  $\mathbf G_m$ over $\operatorname{Spec}F$, which is the scheme torus
  `schemeTorus d` of [Scheme](Scheme.md) by definition.
- Over $\mathbf R$, with $K=\mathbf C$ and either embedding $\tau$, the second
  conjunct is `readsClassSign_realTate τ` in
  [RealTateIntegral](RealTateIntegral.md), for the cocharacter pairing
  `HasRealNormValue`.

## How the two cited theorems are proved

Both use `readsClassSign_iff_orbitalClass` in [TateIntegral](TateIntegral.md).
Given the local classification `LocalClasses d` that `localStatement`
supplies in both cases, the class of every geometric transporter from
$M_d(z)$ to $\delta$ is one explicit class `orbitalClass`, the norm boundary
of the unit $\delta_{12}/b$ (in the Lean code the index of $\delta_{12}$ is
`δ.val 0 1`). This identification is `isTorusTransporterClass_iff_orbitalClass`
in [OrbitalInvariant](OrbitalInvariant.md). Hence both the transporter
existence and the pairing conditions of `ReadsClassSign` reduce to existence
of a pairing value at `orbitalClass` and the formula for its value graph.

In the nonarchimedean case, local torus duality gives a unique pairing value
at every class (`existsUnique_hasTorusValue` in
[Invariant](../TransferFactor/Invariant.md), for the norm-one torus, which is
a torus by `WeilGm.normOne_isTorus_of_finite_separable`). The theorem
`orbitalClass_pairing` in [OrbitalInvariant](OrbitalInvariant.md) computes
that value at `orbitalClass` as $\operatorname{classSign}(z,\delta)$.

In the real case, `hasRealNormValue_iff_sign` in
[RealBoundary](../LocalDuality/RealBoundary.md) says that the pairing value
at the norm boundary of a real unit $t$ is exactly the sign of $t$. The
witness evaluates a cocharacter at $-1$ and compares it with the boundary
cocycle at complex conjugation. With $t=\delta_{12}/b$, the entry formula of
`LocalClasses` (via `normWeight_unit`) identifies this sign with
$\operatorname{classSign}(z,\delta)$. This is `orbitalClass_real_pairing`.
The same equivalence at the sign itself supplies a value.

No general torus duality hypothesis appears: `kappaStatement` has no
premises, and its axioms are `propext`, `Classical.choice` and `Quot.sound`.
