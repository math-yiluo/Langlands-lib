# Compact averages of positive scalar translates

`KPArchRadial.splitTuple` collects the infinite components of the positive scalar section of the determinant norm. It is continuous by continuous evaluation on the adelic group.

`IsJointSphericalTest.compactAverage` concerns a locally finite Borel measure on the positive reals and its restriction to a compact set \(S\). It proves that averaging a joint spherical test \(a\) over the scalar translates from \(S\) again gives a joint spherical test. The argument uses continuity of a parameter integral over a compact set. The support lies in the product of the inverse of the section image of \(S\) and the closed support of \(a\). The one-place restrictions have compact support by closed embedding, and their left and right compact invariances follow by integration from the translated tests.

This is a consequence of the scalar action in `KPJointSplitTest`. Its compactness claim concerns the restricted average only.
