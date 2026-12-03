# Double cosets inside a covered standard Levi

For \(I,J\subseteq K\), `KPLeviMinimalReps I J K` consists of the
permutations that increase on each \(I\)-block, whose inverses
increase on each \(J\)-block, and that preserve every \(K\)-block.
`kpLevi_doubleCoset_bijective` sends a permutation \(w\) in this finite
type to the double coset of the inverse of `kpPermutationLift σ w`
for \((\widetilde P_I\cap\widetilde M_K,\widetilde P_J\cap\widetilde
M_K)\). The lift comes from `CoverBorelGeometry`, which chooses a
preimage of the permutation matrix under the cover projection.
Projection gives injectivity by linear Bruhat uniqueness. For
surjectivity, lift the two parabolic factors from the relative
linear Bruhat decomposition and absorb the discrepancy in the
kernel into the right parabolic factor. Rank zero uses the unique
permutation.

The cover projection has finite kernel for \(n \ne 0\). The compact-preimage theorem for `LocalSplitData` gives `kpExtension_sigmaCompactSpace` for the cover.

`exists_kpLevi_orderedDoubleCosets` uses the nonarchimedean, locally
compact, Hausdorff and sigma-compact topology of the covered Levi and
closedness of the relative parabolics. It applies the closed subgroup
orbit ordering and replaces the resulting representatives using the
double-coset bijection.

The inverse representative convention is the one in
Bernstein–Zelevinsky, *Induced representations of reductive p-adic
groups. I*, §6.4, printed p. 468 (PDF p. 29). Literature ID
`bernstein-zelevinsky-1977-induced-i`, SHA-256
`8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
