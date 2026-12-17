# Identifying the squared toral Jacobian

`toralJacobian_of` reduces `ToralJacobianStatement` to the order of the Weyl
group being invertible, primality and separation of root forms, the difference
ideal condition, and the two assertions on invariant differentials and their
determinants in `ToralDifferentialStatement` and `ToralFormDiscriminantStatement`.

Work in the symmetric algebra and let \(J\) be the determinant of the transported
gradient rows. The differential formula identifies this matrix entry by entry
with the rows of the invariant generator differentials. Hence their determinant
satisfies \(J^2=Dq\) for \(D\) the product of all root forms. For any root \(a\),
the product includes both \(a\) and \(-a\) at distinct indices, so \(a^2\mid D\).

The upper bounds of `ToralJacobianBounds` show that \(J\) belongs to no prime
ideal avoiding all root forms, and that no root square divides \(J\). The
first bound applied to the zero ideal ensures \(J\ne0\), hence \(q\ne0\).
In the unique factorization domain obtained from polynomial coordinates, any
prime factor of \(q\) divides \(J\). Its ideal must contain a root form, so
it is associated to that root by primality. Writing \(J=ax\) and \(D=a^2d\)
then gives \(x^2=dq\). Primality yields \(a\mid x\), contradicting the second
bound. Thus \(q\) is a unit. Applying the coordinate isomorphism gives a
nonzero scalar, since units in a polynomial algebra over a field are constants.

`toralJacobian` uses `weylOrderUnit`, `toralRootPrime` and `toralWeylFree`
for the bounds above, and `toralDifferential_spec` and `toralFormDiscriminant`
for the divisibility \(D\mid J^2\). It applies to every supplied system of
homogeneous generators and every lattice basis of the specified size. With
no roots, \(D=1\) and the bound away from root hyperplanes applies to every
prime ideal. All identities hold in polynomial rings, also over finite fields.
