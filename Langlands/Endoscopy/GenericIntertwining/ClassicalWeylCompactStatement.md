# A compact subgroup for the Tits representatives and the compact picture

`Langlands.Endoscopy.GenericIntertwining.ClassicalWeylCompactStatement` concerns
split symplectic and odd special orthogonal groups over a p-adic field $F$ and
quasi-split unitary groups for a quadratic extension $E/F$. It fixes the subgroup
$K$ independently of the parabolic and Weyl element. In the split groups this is
`SplitBC.integralModel`, the stabilizer of the lattice obtained by applying
`latticeScale` to the standard lattice. In the unitary group it is
`QuasiSplitUnitary.integralModel`, the stabilizer of the standard lattice over
the integers of $E$.

The statement asserts that $K$ is compact and open and that $G=QK$ for every
parabolic decomposition in `parabolicsWithLevi` for every Levi subgroup. It also
asserts membership in $K$ for every group element whose matrix in the specified
frame is the Tits matrix of a signed permutation. In the unitary case the
permutation must be valid for the linear root system. The matrix equality is a
hypothesis on a group element, so this assertion does not supply the existence
of a representative.

This is an auxiliary statement for the compact realization of the intertwining
operators in AGIKMS, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and its proof in
§A.6. It combines the standard parabolic decompositions in `SplitBCIwasawaProof`
and `UnitaryIwasawaProof` with the explicit Tits matrices. Decomposing both
$a^{-1}$ and $a^{-1}g$ with the same $K$ gives the decomposition for the
conjugate $aPa^{-1}$. The lattice scaling in the odd orthogonal model allows the
factors of $2$ in the pinned matrices even at residue characteristic two. These
properties let one restrict induced sections to the same $K$ throughout a
composition and translate them by the chosen representatives inside $K$.
