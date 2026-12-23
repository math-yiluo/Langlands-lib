# Closedness of adelic orbits in the strongly regular elliptic locus

`regularAdelicOrbitClosed` proves
[RegularAdelicOrbitClosedStatement](RegularAdelicOrbitClosed.md).
Let $y$ lie in the specified adelic locus. By
`InnerIdentification.exists_closed_isLocallyConstant` in
[AdelicClassCompactFinitenessProof](AdelicClassCompactFinitenessProof.md),
there is a closed subset $D$ of the adelic group containing the locus on
which the map $x\mapsto [x]$ to adelic conjugacy classes is locally constant.

Membership in `adelicLocus` depends only on the adelic conjugacy class,
since the defining equality applies `fromAdeles` to that class. Hence
every conjugate of $y$ also belongs to $D$. By
`ConjClasses.mk_eq_mk_iff_isConj`, the orbit of $y$ is exactly the image
under $D\hookrightarrow G(\mathbb A_F)$ of the fibre over $[y]$.
The fibre is closed by local constancy, and the inclusion is a closed map
because $D$ is closed. This proves closedness in the entire adelic group.
