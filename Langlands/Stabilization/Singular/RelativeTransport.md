# Transport of ellipticity and the relative Kottwitz group

Consider two homomorphisms $j:P\to J$ and $i:I\to G$ of connected
reductive groups over a number field. Assume given equivariant integral
equivalences $L:\pi_1(P)\to\pi_1(I)$ and $R:\pi_1(J)\to\pi_1(G)$ with
$R\pi_1(j)=\pi_1(i)L$.

`RelativeTransportStatement` asserts that $L$ restricts to an equivariant
equivalence of the kernels, and the vanishing of invariant integral
linear forms on these kernels is equivalent on both sides. Pullback by
the restriction preserves and reflects the existence of a lift of a
fixed character to a character fixed under any group mapping to the
absolute Galois group. It therefore identifies the two `kottwitzGroup`
subgroups by a multiplicative equivalence, directed from the group for
$i$ to the group for $j$.

For the two centralizer inclusions at a rational lift, this is the
comparison of the relative character data underlying the count in
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.6,
pp. 394–395. The kernel description and lifting conditions are those
of `RelativeCentre`.
