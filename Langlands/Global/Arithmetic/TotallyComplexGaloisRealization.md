# Totally complex Galois realization

`Langlands.Global.FieldRealization.totallyComplexGaloisRealization` realizes a
finite Galois extension of finite extensions of `ℚ_[p]` by an extension of
number fields of the same relative degree. The base number field is totally
complex. The selected finite place has a
unique upper place. Both completion equivalences are bicontinuous for the
canonical module topologies. They respect the embedding on base-field elements
and intertwine the two Galois groups on upper-field elements.

The proof takes the rational CM model `cmModel` of the local normal closure
`localNormalClosure` over `ℚ_[p]`. The model generates the normal closure over `ℚ_[p]`. Its chosen square
root of a negative rational maps into `ℚ_[p]`, so it belongs to the preimage of
the local base field. This makes the global base totally complex. The model-field
Galois comparison gives the degree equality and Galois group isomorphism. The
spectral norms are compatible along the local extension and invariant under
its Galois group. The completion comparison for these norms gives the unique
place and the two equivariant identifications.

The construction uses the split imaginary quadratic in Guy Henniart,
*Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Inventiones Mathematicae 139 (2000), §3.3, printed p. 449,
PDF p. 11. The source chooses an imaginary quadratic with `p` split and forms
its compositum with the totally real realization. Here the module
`CMGaloisModel` makes this compositum inside the rational model of the local
normal closure. The completion data come from `GaloisModelRealization`.

Source `henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
