# Smooth local formulas for joint archimedean transfer

`HasSmoothMixedModel C u` means that near each point of the pure archimedean cover, `u` is given by a function of the projected mixed matrix, smooth at the projected point. The function may depend on the point of the cover. This allows distinct values on different sheets.

`smoothMixedModel_jointTransfer` derives this property from radial matching operators and a joint spherical test that is smooth in mixed coordinates. Lift the given point through `kpArchAssembly` to a family of local covering elements. Each weight has a smooth local expression in its real or complex matrix. The lemma `local_weight` composes this expression with the smooth coordinate projection `readPlace` and pulls the neighborhood back by evaluation at the place. The smooth product follows by induction from real smoothness of multiplication on the complex numbers.

The finite intersection of these neighborhoods gives one neighborhood in the product of the covers. There `jointTransfer_assembly` expresses the transfer as the product of the weights times the joint test evaluated at the tuple of substituted points. The spherical identity `eval_mixedRoot` expresses the latter factor by the smooth joint root representative. The assembly map is an open quotient, so the equality with this smooth expression holds on a neighborhood of the original point.

`SignedTransferData.smoothMixedModel` applies the result to the full compact average of the signed test. Its smoothness in mixed coordinates follows from membership in the space of smooth compact kernels. The argument uses no global choice of a continuous splitting of the cover.
