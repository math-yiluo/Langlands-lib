# Proper identity components from maximal prime-power torsion growth

Chevalley's quotient theorem and the torsion growth bound give a proper
identity component when the prime-power torsion has the growth of an abelian
variety of the ambient dimension. The argument is the special-fibre step in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4, Theorem 5.

Let `G` be the smooth quasi-compact commutative group over the algebraically
closed field. Its components are open by local Noetherianity, and compactness
makes their number finite. The rational-point component quotient therefore
has finite cardinal `C`. At every level the kernel of the projection to this
quotient lifts through the open and closed identity component `J`. The
lift stays in the same torsion level by monicity. The cardinal of a finite
level is at most the product of the cardinal of this kernel and `C`.

A Chevalley quotient `J → A` has smooth connected affine kernel `K`.
The quotient map is smooth with connected source, so it has a constant
smooth relative dimension `c`. The kernel square is a base change of the
quotient map, so `K` also has relative dimension `c` over the field. Let
`a` be the relative dimension of `A`. Composition gives `J` relative
dimension `c + a`. The open immersion of `J` into `G` gives `J` the
relative dimension `d` of `G`, and uniqueness of smooth relative dimension
over a field gives `d = c + a`.
The level map to `A` has kernel inside the corresponding level of `K`.
The abelian torsion count and the affine bound give the upper bound
`C * n ^ (2 * a + c)` for the original group's `n`-torsion.

For `n = ℓ ^ C`, the assumed lower bound `n ^ (2 * d)` and cancellation
of the positive power `n ^ (2 * a + c)` give `n ^ c ≤ C`. If `c` is
positive then `n ≤ n ^ c`, while `C < ℓ ^ C`. Thus `c` is zero. The
connected kernel is étale with a rational identity section, so its
structure morphism is an isomorphism. A homomorphism with trivial kernel
is a monomorphism. The quotient map is smooth, hence flat and locally of
finite presentation, so as a monomorphism it is an open immersion, and
surjectivity makes it an isomorphism. Properness
of `J` follows from that of `A`.

The registered source is `bosch-lutkebohmert-raynaud-1990-neron-models`,
SHA-256 `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`,
§7.4, Theorem 5 and proof, printed pp. 183–184 (PDF pp. 190–191), with the
commutative affine decomposition referred to in §7.3, printed p. 178
(PDF p. 185).
