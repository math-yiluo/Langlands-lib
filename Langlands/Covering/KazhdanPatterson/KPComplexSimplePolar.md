# The complex simple-reflection integral in disk coordinates

`KPComplexSimplePolarStatement` expresses the simple-reflection intertwining integral for a complex flat family at a unitary element as a Mellin transform when \(\operatorname{Re}(s_i-s_j)>0\). For adjacent coordinates \(i,j\), the angular order is \(k_j-k_i\), the Mellin variable is \(2(s_i-s_j)\), and the factor outside the Mellin transform is \(2(-1)^{k_i}\).

The proof embeds the rank-two Iwasawa identity in the adjacent block. It uses the simple-fiber character on the signed diagonal to obtain the angular weight and the power of the disk radius. The diagonal lower entry has modulus \(\sqrt{1+|x|^2}\) and direction \(\exp(i\arg x)\). The upper unipotent acts trivially on the left. Flatness replaces the value at parameter \(s\) on the compact factor times the unitary argument by the value at parameter zero. The normalization of the complex self-dual measure gives the factor two, and `kpComplexPolarCoordinates` gives the Mellin transform.

The amplitude `complexPolarAmplitude` is continuous on the plane and \(C^2\) on the closed disk of radius one half whenever the section is smooth. The proof composes the block matrix and right multiplication in matrix coordinates with the smooth extension on invertible matrices. These computations give the compact-coordinate form of the complex rank-one integral in Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6.

`kpComplexSimplePolar_eval` gives the pointwise kernel for a fixed principal-series section at an arbitrary right argument. Its disk amplitude uses the section at that parameter. The flat-family formula then uses the unitary right argument to replace those disk evaluations by the evaluations at parameter zero.
