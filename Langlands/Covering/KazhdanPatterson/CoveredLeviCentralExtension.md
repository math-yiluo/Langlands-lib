# The extension by a central character on the covered Levi

This module carries out, for the actual covered Levi subgroup, the
step in which Mezo extends a representation of the determinant-power
subgroup \(\widetilde M^{e}\) by a character of the centre
\(\widetilde Z\) of the covering group to the product
\(\widetilde Z\widetilde M^{e}\). It applies the generic extension of
`CentralCharacterExtension` to the subgroups below, and specializes it
to the genuine tensor of `localAmbientPowerTensor`.

## Setting

\(F\) is a field, \(A\) a commutative group, \(B\) a block shape of
\(r\), \(e\) a natural number and \(\sigma\) a central two-cocycle on
\(\mathrm{GL}_r(F)\) with values in \(A\). The covered Levi
\(\widetilde M\) is `leviPreimage B σ`, the full preimage of the block
diagonal subgroup in the extension of \(\sigma\), and \(\widetilde
M^{e}\) is `coveredLeviPowerSubgroup B e σ`, the subgroup of elements
whose block determinants are \(e\)-th powers.

## The centre and the commuting product

- `center_le_leviPreimage`: the centre of the extension lies in
  \(\widetilde M\). A central element projects to a central matrix, so
  to a scalar matrix (Mathlib's
  `Matrix.GeneralLinearGroup.center_eq_range_scalar`), and a scalar
  matrix is block diagonal (`BlockShape.leviEmbedding_diagonalScalar`).
- `coveredLeviAmbientCenter` is the centre of the extension as a
  subgroup of \(\widetilde M\); it is normal, and
  `coveredLeviAmbientCenterEquiv` identifies it with
  `Subgroup.center σ.Extension`. `coveredLeviCenterCharacter` transports
  a character of that centre along this identification.
- `coveredLeviAmbientCenter_le_centralizer`: the centre commutes with
  every subgroup of \(\widetilde M\).
- `leviPreimageCoefficientInclusion` is the coefficient inclusion
  \(A\to\widetilde M\); for \(A\) the \(n\)-th roots of unity in \(F\)
  it is `leviCoefficientInclusion`
  (`leviPreimageCoefficientInclusion_eq_leviCoefficientInclusion`). Its
  image lies in \(\widetilde M^{e}\), and
  `coveredLeviPowerCoefficientInclusion` is the inclusion \(A\to
  \widetilde M^{e}\). It agrees with `powerLeviCoefficientInclusion`
  under `coveredLeviPowerEquiv`
  (`coveredLeviPowerEquiv_comp_coefficientInclusion`).
- `coveredLeviCenterPowerSubgroup` is the subgroup
  \(\widetilde Z\sqcup\widetilde M^{e}=\widetilde Z\widetilde M^{e}\)
  of \(\widetilde M\). It is normal and contains the coefficients
  (`leviPreimageCoefficientInclusion_mem_coveredLeviCenterPowerSubgroup`).
- `commutatorElement_mem_coveredLeviPowerSubgroup`: every commutator
  of two elements of \(\widetilde M\) lies in \(\widetilde M^{e}\). The
  commutator projects to the block matrix of commutators, whose block
  determinants are \(1=1^{e}\). Equivalently, the quotient of
  \(\widetilde M\) by \(\widetilde M^{e}\), and so by any subgroup
  containing it such as \(\widetilde Z\widetilde M^{e}\), is abelian;
  the module states only the commutator form.

## The extension

Here the extension of \(\sigma\) carries an arbitrary topology, its
subgroups carry the subspace topologies, and \(\widetilde M^{e}\) is
assumed open in \(\widetilde M\). Further inputs are a faithful
character \(\varepsilon\) of \(A\), a character
\(\omega\colon\widetilde Z\to\mathbb C^\times\), a genuine smooth
representation \(\tau\) of \(\widetilde M^{e}\) for the coefficient
inclusion and \(\varepsilon\), and the hypothesis
`CentralCharacterCompatible` that every element of
\(\widetilde Z\cap\widetilde M^{e}\) acts under \(\tau\) by its value
under \(\omega\).

`coveredLeviCentralExtension` is then the genuine smooth
representation of \(\widetilde Z\widetilde M^{e}\) on the space of
\(\tau\), for the coefficient inclusion and \(\varepsilon\), in which
\(zh\) acts by \(\omega(z)\tau(h)\)
(`coveredLeviCentralExtension_product`). Its restriction to
\(\widetilde M^{e}\) is \(\tau\) (`coveredLeviCentralExtension_power`),
the centre acts by \(\omega\) (`coveredLeviCentralExtension_center`),
any action on the same space with these two restrictions equals it
(`eq_coveredLeviCentralExtension`), and it is irreducible exactly when
\(\tau\) is (`isIrreducible_coveredLeviCentralExtension_iff`).

`genuine_of_centralCharacterCompatible`: if the space of \(\tau\) is
nonzero, the compatibility forces \(\omega(a)=\varepsilon(a)\) for
every coefficient \(a\in A\), which lies in the centre by
`CentralTwoCocycle.inl_mem_center`. So \(\omega\) is genuine, which
Mezo assumes; the module does not need it as a hypothesis.

## Over a nonarchimedean local field

Now \(F\) is a nonarchimedean local field, \(e\) is nonzero in \(F\),
and the extension carries the topology of an open local splitting
\(D\) of its projection.

- `coveredLeviCenterPowerSubgroup_finiteIndex`: \(\widetilde
  Z\widetilde M^{e}\) has finite index in \(\widetilde M\), since it
  contains \(\widetilde M^{e}\) (`coveredLeviPowerSubgroup_finiteIndex`).
- `isOpen_coveredLeviCenterPowerSubgroup`: it is open, since it
  contains the open subgroup `coveredLeviPowerOpenSubgroup`.
- `coveredLeviPowerTransport` is the functor pulling genuine smooth representations of
  the ambient determinant-power preimage `powerLeviPreimage B e σ` back
  to \(\widetilde M^{e}\) along the inverse of
  `coveredLeviPowerEquivContinuous`.

For the tensor, the further inputs are those of
`localAmbientPowerTensor`: block cocycles \(\kappa_i\), a
homomorphism \(H\colon F^\times\to\operatorname{Hom}(F^\times,A)\)
and an integer \(c\) giving the twisted block cocycles
`twistedBlockCocycle`, a comparison `NormalizedTwoCocycle.MapData` from
`blockLeviCocycle B κ H c` to \(\sigma\) over the block embedding
with the identity on coefficients, the hypothesis \(a^{e}=1\) for
every \(a\in A\), open local splittings \(D_i\) of the twisted block
covers, a nonempty block shape, and genuine smooth representations
\(V_i\) of the determinant-power preimages
`powerFactorPreimage B e κ H c i` in the block covers.

`coveredLeviPowerTensor` is the transport of
`localAmbientPowerTensor` of the \(V_i\) to \(\widetilde M^{e}\). By
`coveredLeviPowerTensor_projection`, the image of a tuple \(x\) of
block elements under the central product map of
`localAmbientPowerPresentation`, regarded in \(\widetilde M^{e}\)
through `coveredLeviPowerEquiv`, acts by the external tensor of the
actions of the \(V_i\) on the coordinates \(x_i\).
`coveredLeviPowerTensor_compatible_iff` restates compatibility of this
tensor with \(\omega\) through the blocks: it holds exactly when every
such tuple whose image is central acts on the tensor product by
\(\omega\) of that image.

## Sources

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85).
On printed p. 87 (PDF p. 4),
\(\widetilde Z\) is the centre of the covering group, which need not be
the preimage of the centre of \(\mathrm{GL}_r(F)\). In §4, printed
pp. 88–89 (PDF pp. 5–6), \(\omega\) is a genuine character of
\(\widetilde Z\), and the genuine irreducible admissible
representations \(\rho_i\) of the covered blocks satisfy the
compatibility (4),
\(\rho_1(m_1)\cdots\rho_\ell(m_\ell)=\omega(m)\) for
\(m\in\widetilde Z\cap\widetilde M^{n}\). In Steps 1 and 2 (printed
pp. 88–89) the tensor product of irreducible constituents \(\rho'_i\)
of the restrictions of the \(\rho_i\) to the power subgroups agrees with \(\omega\) on
\(\widetilde Z\cap\widetilde M^{n}\) by (4), and is extended to
\(\widetilde Z\widetilde M^{n}\). Here \(e\) plays the role of
Mezo's \(n\).

The module takes the representations of the determinant-power blocks
as inputs, so the compatibility it uses is the one on the tensor of the
\(\rho'_i\). The tuples in `coveredLeviPowerTensor_compatible_iff` lie
in the separate twisted block covers and are compared with the
ambient cover through the given comparison data, whereas Mezo's
\(m_i\) lie in subgroups of the ambient cover. The module does not
derive the compatibility from (4) for representations of the full
block covers.

At the beginning of Step 3, at the end of printed p. 89 and the top of
p. 90 (PDF pp. 6–7), Mezo notes that \(\widetilde M^{n}\) has finite
index in \(\widetilde M\), because \(F^\times/F^{\times n}\) is finite,
and that \(\widetilde M/\widetilde Z\widetilde M^{n}\) is a finite
abelian group, choosing diagonal representatives. The module does not
state that the quotient is abelian. It proves the commutator statement
`commutatorElement_mem_coveredLeviPowerSubgroup` by the derived
argument above, which uses block commutators rather than diagonal
representatives. The containment of \(\widetilde Z\) in
\(\widetilde M\) is derived as above; Mezo writes
\(\widetilde Z\widetilde M^{n}\) as a subgroup of \(\widetilde M\)
without comment.
