# Regular representations of the completed Harris algebra

The scalar extension of the center \(K\) to \(\mathbb Q_p\) decomposes into the fields at the places above \(p\). The definition `padicCenterChart` expresses this decomposition over \(\mathbb Q_p\). Its scalar matrix embeddings agree with the images of the original center under the place-wise matrix charts.

Given splitting charts of common size \(n>0\) at the places over \(p\),
`padicRegularRepresentationEquiv` takes a finite-dimensional unital
\(\mathbb Q_p\)-representation of the completed algebra of dimension
\([K:\mathbb Q] n^2\). Its trace on the original center must come from a
single rational linear functional on \(K\). The rational trace theorem for
field products gives dimension \(n^2\) over the center in every summand.
These are the dimensions of the regular matrix modules. The product
regular-module theorem gives the intertwining isomorphism.
