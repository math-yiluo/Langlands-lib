# Compact reduction to columns with standard Gram matrix

`HasStandardColumnReduction` asks for two fixed compact sets of columns,
one real and one finite adelic. For each positive real $t$ and symmetric
real shear parameter $z$, there must be rational columns $x,y$ with
$$[x,x]=[y,y]=0,\qquad [x,y]=1,$$
whose finite images belong to the finite adelic compact set and
whose scaled real images $sg_{t,z}x,s^{-1}g_{t,z}y$ belong to the real
bound for some $s\geq1$. Here $g_{t,z}$ is `columnDeformation`.

`hasStandardColumnReduction` derives these bounds over a finite-dimensional
simple rational algebra in which every nonzero element is invertible.
Apply `hasFiniteColumnGram` followed by `exists_finite_column_changes`.
The changes commute with deformation by right linearity and with scaling
because they are diagonal whenever the scale differs from one.

For columns $u,v$ with normalized first Gram row the final correction
$v+u([v,v]/2)$ makes the second column isotropic. It commutes with the
real deformation because the latter preserves the pairing. Scaling $u,v$
by $s,s^{-1}$ multiplies the correction term by $s(s^{-1})^2=s^{-1}$.
The changes and correction also commute with scalar extension at the
finite places. Thus at both sets of places it suffices to take continuous
images of compact sets of inputs and the finite set of coefficients, as
implemented in `compact_column_operations`.
