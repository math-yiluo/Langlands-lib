# Root-power characters at a split complex place

Let \(s\) be a homomorphic lift of insertion at one complex place into the
adelic cover. Suppose the coefficient group is killed by \(n\), and write
\((k_i,e_i)\) for the polar data of the inducing character on the lifted
diagonal, using the normalized absolute value \(|z|_{\mathbb C}=|z|^2\).
`KPComplexPlaceRootWeightsStatement` gives a presentation of the actual
complex component of the Hecke character for the coroot \((i,j)\), with
weight \(n(k_i-k_j)\) and exponent \(n(e_i-e_j)\).

`kpRootPowerElement_complexPlace` projects the split coroot to the
adelic coroot of the corresponding one-place idele. Every complex unit
has an \(n\)th root. The commutator of the lift at this root with any
lift of the coordinate sign belongs to the central kernel, since the
projections are diagonal. Raising it to \(n\) gives the identity, so the
sign correction in `kpRootPowerLift` is trivial on the split coroot.

`kpComplexPlaceRootWeights` evaluates the inducing character on the
resulting \(n\)th power. Its values on one-coordinate diagonals give the
two polar factors, whose quotient to the power \(n\) supplies the
presentation. The proof uses `IsKPRootPowerHeckeCharacter.onIdeles_eq`
to identify the actual Hecke character there.

This is the complex-place computation for the root-power character in
Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, pp. 109–110.
The split complex factor is described in §0.1, p. 42 and §I.6, p. 101.
