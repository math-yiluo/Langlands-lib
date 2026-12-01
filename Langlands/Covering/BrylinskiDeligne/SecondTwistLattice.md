# The abelian lattice sequence of the second L-group twist

Let \(p\) be a split pinning over a field \(F\) with cocharacter lattice \(Y\).
Fix a Weyl-invariant integral quadratic form \(Q\) on \(Y\), a lattice datum
\((Q,E,f)\) (`LatticeDatum p Q E`), and a positive degree \(n\), encoded as a
natural number with `[NeZero n]`. The construction works over any field \(F\)
and uses no roots-of-unity hypothesis.

The module constructs the abelian extension of Gan–Gao (5.1)

\[
1\longrightarrow F^\times/F^{\times n}
\longrightarrow E_{Q,n}/s_f(Y^{\mathrm{sc}}_{Q,n})
\longrightarrow Y_{Q,n}/Y^{\mathrm{sc}}_{Q,n}
\longrightarrow 1.
\]

The congruence lattice \(Y_{Q,n}\) consists of the \(y\in Y\) with
\(B_Q(y,z)\in n\mathbb Z\) for every \(z\in Y\), where \(B_Q\) is the
polarization of \(Q\). The module `ModifiedCorootLattice` defines
\(Y^{\mathrm{sc}}_{Q,n}\) as the span in \(Y_{Q,n}\) of all modified coroots
\(\alpha^\vee_{Q,n}=n_\alpha\alpha^\vee\), where
\(n_\alpha=n/\gcd(n,Q(\alpha^\vee))\), and gives its basis of modified simple
coroots. The maps `congruenceLatticeHom` and `modifiedCorootQuotientHom` are
the inclusion into \(Y\) and the projection onto
\(Y_{Q,n}/Y^{\mathrm{sc}}_{Q,n}\), expressed as homomorphisms of
multiplicative groups.

## The intermediate extension

`congruencePullback` pulls \(E\) back to \(Y_{Q,n}\) using
`pullbackExtension`. It is central, and the commutator of two elements over
\(y,z\in Y_{Q,n}\) is the image of \((-1)^{B_Q(y,z)}\) under the inclusion
of \(F^\times\) (`congruencePullback_commutator`). `CongruenceExtension` is
the `CentralPushout` along the reduction `unitsModPowCenter` from
\(F^\times\) to \(F^\times/F^{\times n}\) (`UnitsModPow F n`).
`congruenceExtension` is its bundled extension of \(Y_{Q,n}\).

Since the reduction is surjective, `centralPushoutFromOld_surjective` shows
that every element of \(E_{Q,n}\) comes from the pullback. Each
\(B_Q(y,z)\) is a multiple \(nc\) of \(n\), so the image of the commutator
in the pushout is trivial because \((-1)^{nc}=((-1)^c)^n\).
`congruencePushout_commute` proves commutativity and gives a `CommGroup`
instance on \(E_{Q,n}\).

## The signed lift and splitting

Let \(s(\alpha^\vee)\) be the distinguished lift of a simple coroot in the
rigidified extension \(E_{Q_{\mathrm{sc}}}\)
(`SimplyConnectedLatticeExtension p Q.form`). `modifiedSimpleCorootLift`
defines

\[
s_{Q_{\mathrm{sc}}}(\alpha^\vee_{Q,n})
=s(\alpha^\vee)^{n_\alpha}
 (-1)^{Q(\alpha^\vee)\binom{n_\alpha}{2}},
\]

where the sign is included from \(F^\times\). The projection of this element
is \(n_\alpha\) times the corresponding simple coroot in the coroot lattice
(`modifiedSimpleCorootLift_projection`).

Gan–Gao §5.2, p. 214 takes the residue of the rank-one torus lift at
\(\alpha^\vee(\tau^{n_\alpha})\). Brylinski–Deligne (11.1.4) and (11.1.5)
give the torus multiplication law with defect \(Q(\alpha^\vee)\{a,b\}\)
at a pair \(a,b\) of torus parameters. Bilinearity of the symbol gives the
defect \(Q(\alpha^\vee)\binom{k}{2}\{\tau,\tau\}\) between the \(k\)-th
power of the lift at \(\alpha^\vee(\tau)\) and the lift at
\(\alpha^\vee(\tau^k)\). By (11.1.8) the residue of \(\{\tau,\tau\}\) is
\(-1\). This residue equals its inverse, so solving for the lift at
\(\alpha^\vee(\tau^k)\) gives the displayed correction at \(k=n_\alpha\).

`modifiedSimpleCorootPoint` applies \(f\) to this lift, takes the
\(E\)-coordinate of the result, and pairs it with \(\alpha^\vee_{Q,n}\).
The compatibility `comparison_fst_rightHom` and the projection of the signed
lift make this a point of the pullback. Its class in \(E_{Q,n}\) is the
value of `congruenceSplitting` on the corresponding basis vector
(`congruenceSplitting_basis`). The construction extends these values
\(\mathbb Z\)-linearly in the additive group underlying \(E_{Q,n}\).
This gives the homomorphism \(s_f\) from its values on the modified simple
coroots. The equality `rightHom_comp_congruenceSplitting` identifies the
projection composed with \(s_f\) with the inclusion
\(Y^{\mathrm{sc}}_{Q,n}\hookrightarrow Y_{Q,n}\).

## The quotient and its comparison maps

`SecondTwistLattice` is the group quotient of \(E_{Q,n}\) by the image of
\(s_f\), and `secondTwistLatticeExtension` is the `GroupExtension` in (5.1).
The inclusion of \(F^\times/F^{\times n}\) stays injective because an
element of the image of \(s_f\) over zero is trivial. The composite of the
inclusion and projection is trivial. If a class projects to zero, its
representative lies over \(y\in Y^{\mathrm{sc}}_{Q,n}\). Multiplying by
\(s_f(y)^{-1}\) gives a representative in the image of
\(F^\times/F^{\times n}\). The projection is surjective by lifting first
to \(Y_{Q,n}\) and then to \(E_{Q,n}\).

For an isomorphism of lattice data at fixed \(Q\),
`LatticeDatum.Iso.congruenceExtensionHom` applies the induced map of
pullbacks and the identity on the coefficient quotient. It commutes with
the two extension maps. The commutative square for \(f\) preserves the
points over the modified simple coroots and hence the splitting
(`congruenceExtensionHom_comp_congruenceSplitting`). The induced
`LatticeDatum.Iso.secondTwistLatticeEquiv` is a `GroupExtension.Equiv` of
the quotients that commutes with the inclusion and projection.

For the incarnation of a bisector datum \((D,\eta)\),
`incarnation_comparison_modifiedSimpleCorootLift` identifies the
\(E\)-coordinate of \(f(s_{Q_{\mathrm{sc}}}(\alpha^\vee_{Q,n}))\) with
\((\alpha^\vee_{Q,n},\eta(\alpha^\vee_{Q,n}))\), as in Gan–Gao §5.3.
Here \(\eta\) is evaluated on \(n_\alpha\alpha^\vee\) in the coroot lattice.
`LatticeSignExtension.mk_pow` gives the power formula
\((y,a)^m=(my,a^m(-1)^{D(y,y)\binom m2})\). At \(y=\alpha^\vee\),
the identity \(D(y,y)=Q(y)\) makes this sign cancel the sign in the signed
lift. The remaining coefficient is \(\eta(\alpha^\vee)^{n_\alpha}
=\eta(n_\alpha\alpha^\vee)\).

## Sources

- Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), §5.1, pp. 212–213 for the lattices, §5.2,
  pp. 213–215 for the pushout, splitting and (5.1), and §5.3, p. 215 for
  the bisector comparison and functoriality. The source ID is
  `gan-gao-2018-langlands-weissman-program` and the retained PDF has
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Brylinski–Deligne, *Central extensions of reductive groups by \(K_2\)*,
  Publ. Math. IHÉS 94 (2001), §11.1, pp. 73–74, formulas (11.1.4),
  (11.1.5) and (11.1.8) for the defect and its residue. The source ID
  is `brylinski-deligne-2001-central-extensions` and the retained PDF has
  SHA-256 `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
