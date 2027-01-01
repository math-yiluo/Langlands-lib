# Rigidity of the standard dual inclusion

Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), §6.2, p. 1280, uses the inherited pinning
of the standard dual Levi to compare the twisted ambient action with the
pinned action. The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

`LeviDualRigidityStatement` is a derived uniqueness criterion for this
comparison. Fix split pairings on the same torus with equal pairing and
an embedding of root indices respecting roots, coroots and the given simple
systems. Fix actual pinned dual groups in two matrix models. Any two group
homomorphisms between their matrix duals agree if each carries every common
torus point and each normalized simple-root point to its prescribed ambient
point. The root parameters must agree exactly. This applies to abstract
homomorphisms, without assuming injectivity, continuity or algebraicity.

The key is the rank-one normalization in the target. A map preserving the
torus and simple-root coordinates carries each simple Tits element to the
unique such element of the ambient group. Conjugation by these elements
then recovers all root subgroups from the simple ones. Over the complex
numbers the maximal torus and all root groups generate the source group
on points. This yields uniqueness for the fixed alignment. Existence and
the verification of alignment for a twisted action are separate issues.
