# Recovering local support from the imaginary axis

`PW.Levi.imaginarySupport` proves `ImaginarySupportStatement`.

## Changing the evaluation basis

Fix a Levi and a parameter. For a linear map from distributions to
functions of the parameter, suppose the value on one basis vector is
nonzero at that point. Expand this vector in a second compatible basis
using `Module.Basis.linearCombination_repr`. Only the finite support of
its coefficient function enters. By `Blocks.Coordinates.label_eq` all
vectors occurring in the expansion have the same local label. At least
one of them must have nonzero value at the same parameter.

Apply this observation to the linear extension of the Paley–Wiener
family. On the original basis it gives the original rows. Each row is
entire, by membership in some growth stage. If a row is nonzero at a
complex parameter then it is nonzero somewhere on the imaginary axis,
by `entire_ext_imaginary` applied with the zero function. Changing basis
at this imaginary parameter gives the desired nonzero inducing
coordinate. In the reverse direction the change of basis alone gives a
nonzero original row at the given imaginary parameter.

## Comparing labels

Relate an inducing label and an ambient type when they occur together
on a vector of the second basis. The local nonvanishing equivalence
just proved gives `readS` and `readD` for this relation.

For each Levi and fixed inducing label there are finitely many such
vectors by hypothesis. For each Levi and fixed ambient type there are
finitely many local labels by hypothesis. The fibre of each local label
in the second basis is finite, since an infinite fibre would have a
finite subset larger than the bound in `Blocks.Coordinates.card_le`.
Taking images and forming the finite unions over Levis now gives both
finiteness assertions of `CompactTransfer.SupportLink`.
