# Geometric reciprocity over a separable closure

`Langlands.ClassFieldTheory.Local.Artin.GeometricWeilReciprocityStatement`
concerns any nonarchimedean local field \(K\) in `Type` and any specified
separable closure \(\Omega\). The explicit `IsSepClosed` instance for the
Weil projection follows from `IsSepClosure`. The universe of the base
matches `FiniteSymbolSeparationStatement`.

The group \(W_K\) is `Weil.Local.SepClosed.localWeilGroup K Ω`, the
pullback along the geometric integer Frobenius powers with its pullback
topology. The assertion gives a continuous open surjective homomorphism
\(r:W_K\to K^\times\) whose kernel is the topological closure of the
commutator subgroup. For each \(w\), its Galois projection is an arithmetic
Artin lift of \(r(w)^{-1}\). Equivalently its restriction to every finite
abelian subextension is the geometric symbol of \(r(w)\).
This property alone fixes \(r\) even among functions. The normalized
order of \(r(w)\) is the geometric degree of \(w\).

This local input for Kaletha, *On L-embeddings and double covers of tori
over local fields*, §2 p. 1235 and §3.4 pp. 1243–1246, extends the
geometric normalization of `LocalClassField.GeometricWeilReciprocityRelation`
to equal positive characteristic. It works on the Weil group before
abelianization, with the kernel and topology specified above. The
finite-symbol characterization is motivated by `Artin.ArtinLift`,
`FiniteSymbolSeparationStatement` and `ArtinLiftWeilDegreeStatement`.
It concerns one base field at a time. Extension and induction
compatibilities require additional assertions.
