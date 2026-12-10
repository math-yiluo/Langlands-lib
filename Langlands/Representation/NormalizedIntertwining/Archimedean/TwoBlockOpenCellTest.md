# Rectangular tests in two-block open cell coordinates

`twoBlockOpenCellTest` transports a family of tests on lower row frames to the square and rectangular pieces of the open cell. The lower rows of \(w u(X)\) in exchanged column coordinates are \([I_b,X]\). Left multiplication of these rows by \(A\) gives \([A,AX]\). The transport also accommodates a fixed right translate of the open cell.

The coordinate map joins the two pieces and multiplies on the right by a fixed invertible matrix. It is linear and has a continuous inverse given by right multiplication by the inverse matrix followed by splitting the columns. Pullback along this map preserves joint real smoothness, holomorphy in the complex parameter, and common compact support. The row-frame input uses the elementwise matrix norm, and the transported test uses the operator norms of the determinant test family.

This identifies the rectangular variables of the compact test in Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, formula (5.1), pp. 252–254. The block matrix computation is valid over both archimedean fields.
