# The unique Galois-equivariant Tate section

`Langlands.AbelianScheme.canonicalTateLift` proves
[`CanonicalTateLiftStatement`](CanonicalTateLift.md). Let \(k\) be a finite
field of order \(Q\) and let \(q:P\to A\) be a flat surjective homomorphism
locally of finite presentation from a commutative group scheme to an abelian
variety over \(k\), with affine kernel. A quasi-lift is a homomorphism
\(a:A\to P\) over \(k\) with \(q\circ a=[N]_A\) for some \(N>0\).
The proof uses one specially chosen quasi-lift to show that **every**
quasi-lift gives the same Galois-equivariant section after normalization.

## Normalizing a quasi-lift

Fix an algebraic closure \(K/k\) and a prime \(\ell\) invertible in \(k\).
Write \(T(G)\) for the rational Tate module formed from the \(K\)-points
of \(G\), with scalars extended to \(\overline{\mathbf Q}_\ell\).
The maps \(T(f)\) preserve identities, composition and sums. Indeed, base
change of commutative group schemes is additive, `rationalMap_mul` takes
the pointwise product of homomorphisms to the sum of the rational maps,
and extension of scalars preserves these operations. In particular,
`geometricTateMap_nsmul` gives \(T([N]_A)=N\,\mathrm{id}\).

The base change of a homomorphism commutes with the projections to the
models over \(k\). Thus on model points it commutes with precomposition by
\(\operatorname{Spec}(\sigma)\) for every \(\sigma\in\operatorname{Gal}(K/k)\).
By `modelTateAction_natural` this compatibility passes to the rational
Tate modules. Extending scalars with Galois acting trivially on the
coefficients gives `geometricTateAction_naturality`.

Consequently \(T(q)T(a)=N\,\mathrm{id}\) and \(T(a)\) intertwines the
Galois actions. Since the coefficient field has characteristic zero,
\(N^{-1}T(a)\) is an equivariant section even when \(\ell\) divides \(N\).
This proves `equivariantTateSection_of_quasiLift`.

## A single Frobenius power determines the section

Let \(F_G\) be the \(Q\)-power scheme Frobenius of \(G/k\). The theorem
[`finiteFieldQuasiLift`](FiniteFieldQuasiLiftProof.md) supplies a quasi-lift
\(a_0=d\circ c\) of multiplier \(M>0\), where \(c:A\to A\), \(d:A\to P\)
and for some \(e\ge 0\) and \(m>0\),
\[
 d\circ q=[Q^e]_P\circ(F_P^m-[Q^m]_P).
\]
This gives the existence assertion and fixes the power of Frobenius used
for uniqueness.

The arithmetic Frobenius power \(\sigma_m:z\mapsto z^{Q^m}\) is a
\(k\)-automorphism of \(K\). On the spectrum of \(K\) it induces the
\(Q^m\)-power absolute Frobenius. For every model point
\(x:\operatorname{Spec} K\to G\), naturality of absolute Frobenius gives
\[
 x\circ\operatorname{Spec}(\sigma_m)=F_G^m\circ x.
\]
Transporting this equality to sections of the base change and then taking
Tate maps identifies the action of \(\sigma_m\) with \(T(F_G^m)\).

Let \(s:T(A)\to T(P)\) be any equivariant section of \(T(q)\). Set
\(D_G=Q^e\bigl(T(F_G^m)-Q^m\mathrm{id}_{T(G)}\bigr)\). Equivariance
for \(\sigma_m\) alone gives \(D_Ps=sD_A\). Hence
\[
 T(d)=T(d)T(q)s=D_Ps=sD_A.
\]
The image of \(T(d)\) therefore lies in the image of \(s\), on which
\(sT(q)\) acts as the identity. This is the linear algebra in
`image_in_section`. Applying it to \(T(d)T(c)\) gives
\[
 T(a_0)=sT(q)T(a_0)=M s.
\]
Thus `determined_by_factorization` forces \(s=M^{-1}T(a_0)\). Applying
the same result to \(N^{-1}T(a)\) for an arbitrary quasi-lift proves
\(s=N^{-1}T(a)\). Conversely, this equality makes \(s\) equivariant and
a section by the normalization argument.

## Relation to Ngô's canonical lift

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.3,
pp. 123–124, treats the canonical Chevalley sequence of a smooth connected
commutative algebraic group and proves uniqueness by comparing Frobenius
weights. The factorization argument here applies to the given fppf
quotient with affine kernel. It uses the section identity directly and
requires no calculation of the kernel of \(T(q)\).

Source `ngo-2010-fundamental-lemma-published`, *Publ. Math. IHÉS* **111**
(2010), [published edition](https://doi.org/10.1007/s10240-010-0026-7),
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
