# Reference objects and the local changes of polarization

Write \(g\) for the ordinary rational entry. The classical entry acts by
right multiplication by \(g^{-1}\), so the desired Frobenius acts by right
multiplication by \(g\). In the regular division case \(M=K[g]\) is a
maximal subfield of the algebra, with involution induced from the rational
similitude algebra. Indeed the reduced characteristic polynomial is
separable and a power of the irreducible minimal polynomial, hence has
exponent one. The involution sends \(g\) to \(c/g\). In the elliptic case
it acts as complex conjugation on this field. Write \(M^+\) for its fixed
field.

`VirtualReference` uses just the rational entry, the period and ambient
data. It specifies an identification of \(M\) with the joint commutant of
the action and Frobenius, matching the centre, generator and adjoints.
Its Tate clause records the underlying module with its two commuting
actions. This fixes the characteristic polynomial without prescribing
any polarized local frame or twisted class. The map on the commutative
field is multiplicative even though the right action reverses products
on the full algebra.

The similitude torus is given by \(z^*z\) scalar in \(M^\times\). Its
first cohomology uses fixed-field units modulo scalars and norms, by the
exact sequence for \((z,a)\mapsto az^*z\) and Hilbert 90 for restrictions
of scalars. `VirtualChange.Equivalent` writes this relation inside the
ambient algebra over a local field. Commuting with the regular generator
cuts out the base change of \(M\). `VirtualChange` uses rational
representatives in \((M^+)^\times\), sufficient locally by weak
approximation since the norm subgroup is open. The same observation lets
one take rational representatives for the local scalar adjustments.

`VirtualDifferences` has finite support, a separate component at the
residue prime and representative one at infinity. `VirtualReference.Differences`
measures these differences on the actual local spaces by changing the
reference form to \(\lambda b_v\). `VirtualDatum.Realizes` instead
requires both prescribed classes for the object's own polarization with
the specified multiplier.

## Product and localization

`Unobstructed` asks for scalar adjustments, almost all one, making the
product of the local norm characters equal to one. The adjustment at
infinity is allowed even though the class there is neutral. For the
imaginary quadratic field \(L\subset K\) of the Harris data,
\(M=M^+L\) and \(K=EL\). For \(u=a_v b_v\), `EvenAt` first writes
\(N_{M/K}u\) as the image of \(e=N_{M^+/E}u\). It then tests whether
\(N_{E/\mathbf Q}e\) is a norm from \(L\otimes\mathbf Q_v\), including
the split case. By local reciprocity and functoriality under norms this
is equivalent to \(\prod_{w\mid v}\epsilon_w(u)=1\) for the quadratic
characters of \(M/M^+\). Counting failures modulo two therefore gives
the required product. This calculation and the identification with the
cohomological obstruction are proof obligations. The Library's
`Langlands.ClassFieldTheory.Global.quadraticIdeleNormObstruction_eq_one_iff`
provides the global norm criterion after passage to idèles.

`Localizes` asks for a common global representative in those local classes,
including the real condition. `ChangedBy` realizes it via a rational
isomorphism of underlying virtual objects with action, pulling back the
changed form to a rational multiple of an actual rational polarization.
The real condition permits an overall sign, absorbed by this multiple.

The source of the reference type is Kottwitz, *Points on some Shimura
varieties over finite fields*, JAMS 5 (1992), §§10 and 18, pp. 405–410,
437–439. The correction follows Lemmas 17.1 and 17.2, pp. 434–435, and
the last part of the proof of Lemma 18.1, pp. 439–440. The norm coordinates
are a specialization to the regular Harris torus, as in §7 of
`notes/harris/kottwitz-lefschetz-side-programme.md`.
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
