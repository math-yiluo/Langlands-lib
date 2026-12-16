# Dimension of stabilizers after extension of the residue field

`Langlands.GroupScheme.ActionStabilizer.FibreDimensionStatement` compares the
two dimension calculations used for regularity in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§2.1 and 2.3. Take an action of a group scheme
locally of finite type over the base and a family of points \(x:T\to Z\)
whose parameter scheme has a single underlying point \(t\).

The topological Krull dimension of the stabilizer group over \(T\) equals the
dimension of the fibre of the universal stabilizer at \(x(t)\), taken over its
residue field. The dimension here concerns the whole group scheme, including
all its components. In particular \(T\) can be the spectrum of any field.
For the adjoint action this identifies the test for regularity by dimension
equal to rank before and after passing to a geometric point.
