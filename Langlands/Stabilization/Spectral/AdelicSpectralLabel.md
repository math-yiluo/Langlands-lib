# Infinitesimal and spherical labels of adelic representations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.1, pp. 1205–1206, select representations by two characters
\((\nu,c^V)\). X.5.3, pp. 1207–1208, uses the same labels to describe
the support of semi-finite combinations. `AdelicOmegaRep.HasSpectralLabel`
imposes the following two conditions on the ordinary action \(\rho\)
underlying an adelic twisted representation.

## At infinity

Put \(H=G(F_\infty)\). The label \(\nu\) is an algebra character of the
center of the complexified universal enveloping algebra of \(H\).
`HasInfinitesimalLabel` uses a weak formulation. For every central \(z\),
smooth compactly supported test \(h\) on \(H\), vector \(v\) and continuous
linear functional \(\ell\), require
\[
  \int_H (L(z)h)(x)\,\ell(\rho(x)v)\,dx
     = \nu(z)\int_H h(x)\,\ell(\rho(x)v)\,dx.
\]
Here \(x\) is embedded in the adeles with finite component one. The choice
of differential action follows from left invariance of Haar measure.
Replacing \(h(x)\) by \(h(a^{-1}x)\) inserts \(\rho(a)\) to the left
of \(\rho(x)\) after changing variables. Thus we use
`leftRegularTestEnvelopingAction` on the test. This definition uses only
scalar integrals. It leaves comparison with the action on smooth vectors
to a separate argument.

`AdelicTwist.IsHermitian` expresses X.5.3(i) by
\(\nu(z^*)=\overline{\nu(z)}\). The conjugate-linear anti-involution
used here sends a real Lie generator \(X\) to \(-X\), accounting for
complex conjugation and the contragredient.

## Outside the displayed places

The finite set `V` lists the finite places in addition to all archimedean
places. `AdelicLevels` specifies a compact open subgroup at each finite
place. Each adelic point belongs to these subgroups at almost all places.
It also specifies the compact open level in the outside group for each
`V`, with image precisely the product of these subgroups away from `V`
and identity elsewhere.

`UnramifiedOff` requires a nonzero fixed vector for this outside level.
`HasSphericalLabel` also requires the entire fixed space to transform
according to \(c^V\) under the level Hecke algebra. It uses
`HasAwayHeckeCharacter` with the full representation space and assigns
the level volume one. The definition allows general levels. In the
spherical application the outside levels are hyperspecial. Invariance
conditions on a choice of input labels under twisting are separate from
the two scalar action conditions.
