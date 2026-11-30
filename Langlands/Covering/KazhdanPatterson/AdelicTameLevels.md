# Integral levels and the adelic Kazhdan–Patterson extension

`adelicTameLinearLevel` uses the integral linear group at the chosen good
places and the identity subgroup at each exceptional place. The good
places form a cofinite set. They have integral special-linear levels and
the unit–unit identity for the determinant symbol. The determinant
embedding on integral points and the determinant of an integral matrix
verify the level hypotheses of the adelic determinant pullback.

These level statements assume a set \(S\) of places containing almost
every place, with \(J_i\) equal to the integral special linear group
of \(O_i\) for \(i\in S\) and with \(H_i(a,b)=1\) for units
\(a,b\) of \(O_i\) and \(i\in S\).

`steinbergAdelicKPCocycleData` forms the adelic determinant pullback
with twist exponent \(c+1\). At each place its local cocycle is
`kpPullbackCocycle`: the direct pullback along the determinant embedding
of the level-normalized local Steinberg pushout cocycle, multiplied by
\(H_i(\det g,\det h)^{c+1}\). The inputs are the central local
Steinberg kernels, the kernel homomorphisms \(\rho_i\) and the level
splittings, each projecting to the inclusion of its level. The level
normalization of `LevelNormalizedCocycle` multiplies the pushout cocycle
along \(\rho_i\) by the coboundary \(b_i(x)b_i(y)/b_i(xy)\), where
\(b_i\) is the coefficient coordinate of the level splitting, extended
by one outside the level. This changes the cocycle representative and
not the extension class.

The pairings \(H_i\) and the kernel homomorphisms \(\rho_i\) are
independent inputs of this definition, so in this generality the
cocycle need not be an extension of the source. For trivial
\(\rho_i\) the raw pushout cocycle is trivial, and the local cocycle is
the pullback along the determinant embedding of the normalization
coboundary of the level splitting, times the determinant pairing power
\(H_i(\det g,\det h)^{c+1}\). It is that power alone when the level
splittings have trivial coefficient coordinates.

The comparison with the source under local arithmetic hypotheses is a
comparison of extensions at each place. Suppose the coefficient group
is the group of \(n\)-th roots of unity, \(H_i\) is the \(n\)-th
Hilbert symbol of \(E_i\), and the pushout along \(\rho_i\)
represents the extension of \(\mathrm{SL}_{r+1}(E_i)\) attached to that
symbol. For the Steinberg inputs the compatibility used is the
inverse-symbol evaluation \(\rho_i(\text{torus defect at }(a,b))=
H_i(a,b)^{-1}\), which is a hypothesis of the rational lift below and
not of the cocycle definition. Then the local cocycle at each place
represents the extension of \(\mathrm{GL}_r(E_i)\) with
Kazhdan–Patterson parameter \(c\). The exponent is \(c+1\) and not
\(c\) because the parameter of the source is measured from its own
cocycle on the general linear group: by the padding formula on printed
p. 43, the direct pullback with a single appended inverse determinant
has parameter \(-1\), so the twist by the \((c+1)\)-st power of the
symbol gives parameter \(c\) in the sense of printed p. 41.

Identifying the assembled extension with the global extension of §0.2
needs further conditions, which the Lean data does not impose. The
\(E_i\) must be the completions of one global field, with the common
group of roots of unity identified at all places, and at almost every
place the linear level must be the integral linear group of the ring of
integers of \(E_i\) and its lift the canonical lift of printed p. 43,
as required on printed p. 49. Here the subrings \(O_i\) and the level splittings are arbitrary
inputs. Under those conditions the comparison is still one of
extensions and not of cocycles, since the level normalization changes
the cocycle representative.

`steinbergAdelicKPRationalSplitting` lifts the rational diagonal of
\(\mathrm{GL}_r(F)\) to that cocycle extension. Its further hypotheses
are:

- the scalar diagonal, a ring homomorphism from \(F\) to the restricted
  product of the \(E_i\) with respect to the \(O_i\);
- a common natural number \(e\) with \(a^e=1\) for every \(a\in A\)
  and with nonzero image in \(F\);
- the inverse-symbol formula \(\rho_i(\text{torus defect at }(a,b))=
  H_i(a,b)^{-1}\) at every place;
- the product formula \(\prod_i H_i(a,b)=1\) on rational units;
- injectivity of `typeATorusQuotientProjection r F`.

The scalar diagonal makes each rational root parameter, and the inverse
of \(e\), integral at almost every place. There the integral root
parameter can be divided by \(e\), and since \(e\) kills \(A\) the
level splitting and the Steinberg root lift agree; this is how the two
conditions on \(e\) enter. The special-linear descent
`steinbergAdelicIntegralRationalLift` then uses reciprocity on the torus
defects, and the same product formula on the two rational determinants
cancels the determinant twist of exponent \(c+1\).

The construction uses the determinant twist of Kazhdan and Patterson,
*Metaplectic forms*, §0.1, printed pp. 41–43 (PDF pp. 8–10); the
diagonal formula of their local cocycle is on printed p. 39 (PDF p. 6). Their
adelic extension is constructed in §0.2, printed pp. 49–50
(PDF pp. 16–17), and its rational splitting is proved on printed p. 51
(PDF p. 18) by reciprocity on the rational Borel subgroup and extension
by the Bruhat decomposition. The splitting here is derived differently,
by descent from the rational Steinberg group.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
