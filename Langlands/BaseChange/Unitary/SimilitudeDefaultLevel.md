# Compact open product levels from finite adelic subgroups

For an affine group over a number field, `similitudeProjectedLevel C v` is the projection at a finite place of an open subgroup of the finite adelic group. Inserting a point at this place gives a continuous section, so the projection contains a neighborhood of the identity. The product of these levels is open because it contains the initial subgroup.

Suppose `C` is also compact. As in `AdelicL2CommonLevel`, uniform integrality of the local images gives a continuous adelic lift of the product with trivial infinite components. Its image is compact, and projection to the finite adeles gives exactly the desired product level.

`eventually_le_similitudeProductLevel` applies uniform membership on a compact set to the inclusion into the full adeles of a compact product level. Inserting points supported at just one place gives inclusion of the local factors in those of any open product outside a finite set. Two compact open products therefore have equal factors almost everywhere. For groups locally of finite type `similitudeDefaultLevel` uses the projections of `FiniteAdelicGroupPoints.compactOpenSubgroup` to supply one such product.
