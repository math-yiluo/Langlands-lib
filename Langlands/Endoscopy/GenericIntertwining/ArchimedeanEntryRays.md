# Root spaces in the coordinates of a complete linear flag

This is the matrix calculation underlying a single inverted pair in
the reduction of AGIKMS, arXiv:2410.13504v3, §§2.1–2.3. Take the
identity matrix realization of the linear group with adjoint given
by conjugate transpose. The direction system is assumed to label
each pair by the ray of its entry weight, as in `glDirections`.

For \(i\ne j\), write \(\beta_{ij}(H)=\operatorname{Re}(H_{ii}-H_{jj})\).
`entryRay` is the oriented ray of \(\beta_{ij}\). Swapping the indices
negates the ray. Equality of two such rays first forces the pairs
to have the same orientation at the base. Injectivity on positive
pairs from `LinearDirections` therefore gives injectivity on all
ordered pairs with distinct indices. Since every root is an entry
weight, the only root in this ray is \(\beta_{ij}\).

In `mem_entry_raySpace` the commutator with a split diagonal at any
nonzero entry \(X_{kl}\) forces \(\beta_{kl}=\beta_{ij}\). This
leaves just the entry \(X_{ij}\). Conversely, a matrix supported
there belongs to the root space. Evaluation gives the real linear
equivalence `entryEquiv` with the field \(K\). Consequently the
weighted ray sum is \([K:\mathbb R]\beta_{ij}\).

Since \(E_{ij}^2=0\), the corresponding exponential set consists of
the matrices \(1+xE_{ij}\). `entry_images` identifies it and the
opposite exponential set simultaneously with the images of the
upper and lower unipotents of the embedded \(\mathrm{SL}_2(K)\).
Reading the entry gives a continuous left inverse for the upper
coordinate, proving the embedding assertion in `RootImages`.
