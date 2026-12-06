# Weyl transport of Kazhdan–Patterson inducing characters

`kpEisensteinWeylLift` is the rational permutation-matrix homomorphism
followed by the given rational splitting. Its projection to the adelic
group sends \(w\) to the permutation matrix \(P_w\). Conjugation by
\(P_w\) permutes the entries of a diagonal matrix. Permuting a tuple
of ideles preserves its representation by a common scalar times
coordinate powers, so the lifted matrix normalizes
`kpPowerCenterPreimage`.

`kpEisensteinWeylCharacter` transports a character by inverse
conjugation. It agrees with the relation `IsConjugateCharacter`
used in the continuation properties. The identity permutation acts
as the identity, and the action of \(u w\) is the action of \(w\)
followed by that of \(u\). Reindexing the product of idele norms
gives the real exponent \(i\mapsto \lambda(w^{-1}i)\).

Inverse conjugation is continuous in the adelic cover topology.
It fixes the central coefficients and permutes the rational diagonal
torus through the rational splitting. It therefore preserves the
continuity and both character conditions in `IsKPEisensteinCharacter`.

The construction implements the conjugate central character
\({}^w\omega\) in Kazhdan and Patterson, *Metaplectic forms*, §II.1,
printed pp. 108–111, for the power-center preimage used by the
Eisenstein continuation statement.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)
