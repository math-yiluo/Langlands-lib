# Archimedean regularity on the whole product

Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 39–40, uses almost compact representatives on the product of the local Levi groups. This module treats smoothness and finite compact type before restriction. The coordinates are the ones used for geometric Hecke tests in `HeckeTests`.

On each component, `ProductEntry` allows translated matrix coefficients at an archimedean place. `SmoothProduct` means that near each point the function is a smooth function of finitely many such coordinates. `SmoothProduct.combine` concatenates two finite sets of coordinates and composes the resulting pair of functions with a smooth binary operation.

`ArchCompact.ProductFinite` bounds all left and right translates under the chosen archimedean compact group by one finitely generated space of functions on the full component. Together these conditions define `ArchCompact.regular`. In a sum one takes the sum of the two finite spaces. For a product one takes their submodule product. `regular_prod` thus treats arbitrary finite products.

At a finite place a locally constant factor pulls back to a function locally constant on the entire component. Its archimedean translates are all equal, by the support of the compact group at infinity. `HeckeFactor.regular` also treats an archimedean factor, by pulling back the local coordinates and the finite space of translates along the place projection.

`regular_restrict` restricts the coordinates and the space of translates to the central height domain. This gives exactly `SmoothOnDomain` and `ArchCompact.FiniteType`. Uniform bi-invariance at the finite places and the bounds on support are separate conditions.
