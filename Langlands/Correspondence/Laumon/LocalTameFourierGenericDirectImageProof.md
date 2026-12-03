# Generic direct image of the tame Fourier kernel

`tameFourierGenericDirectImage` proves `TameFourierGenericDirectImageStatement`
on the arithmetic generic fibre over \(\eta'\). It gives an isomorphism of
the derived direct image of the restricted kernel with

\[
\operatorname{pr}_y^*j_{y,!}
 \bigl(\mathcal K_\chi(y)\otimes\mathcal L_\psi(1/y)\bigr)
\otimes \operatorname{pr}_{\eta'}^*\mathcal K_\chi(1/t').
\]

The coordinate calculation comes from [Laumon 1987, proof of (2.5.3.1),
printed pp. 165–166](https://www.numdam.org/item/PMIHES_1987__65__131_0/).

The inverse of the generic chart sends the target coordinate \(y\) to the
source point with coordinate \(t=y/t'\). The proof identifies direct image
along the generic chart map with pullback along this inverse. The two
cartesian squares for the kernel open and the punctured \(y\)-line identify
their pulled-back zero extensions with zero extensions from the same
open \(U=\{y\ne 0\}\).

On \(U\), both Artin–Schreier parameters pull back to \(1/y\). The derived
Artin–Schreier pullback comparison identifies the two complexes. Kummer
multiplicativity for \(t=y\cdot(1/t')\) gives the tensor product of the
Kummer lines of \(y\) and \(1/t'\), both with character \(\chi\). The
coordinate of the end map is \(1/t'\), so the second line is the restriction
of the factor pulled back from \(\eta'\) to the whole generic chart.

The proof uses the monoidal pullback isomorphisms, associativity and symmetry
to group the \(y\)-line factors. The open-immersion projection formula moves
the end factor outside extension by zero. The open base-change isomorphism
for \(j_y\) then identifies the result with `tameInfinityGenericProduct`.
The comparisons work for arbitrary \(\chi\) and \(\psi\).
