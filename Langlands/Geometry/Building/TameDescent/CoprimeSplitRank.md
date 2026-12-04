# Maximal split tori under an extension of coprime degree

The module shows that a maximal split torus stays maximal split after
base change to a finite Galois extension whose degree is coprime to the
degree of a Galois splitting field of its centralizer, when that
centralizer is a torus.

## Main statement

`CoprimeMaximalSplitStatement` (universe parameter `u`, proved by
`coprimeMaximalSplit`) assumes:

- a field \(k\), a field \(\Omega\) over \(k\), and intermediate fields
  \(K\), \(L\) of \(\Omega/k\) that are finite Galois over \(k\) with
  \([K:k]\) and \([L:k]\) coprime;
- a group scheme \(G\) over \(k\), a maximal split torus
  \(i\colon S\to G\) and a centralizer datum \(C\) for \(i\) (the
  centralizer \(Z\), its inclusion \(C.j\colon Z\to G\) and
  \(C.s\colon S\to Z\) with \(C.j\circ C.s=i\));
- \(Z\) is a torus and its base change to \(L\) is split.

It concludes that the base change \(i_K\colon S_K\to G_K\) of \(i\) to
\(K\) is a maximal split torus of \(G_K\).

The module also proves, over abstract fields:

- `cocharacterBaseChange_surjective_of_restrictNormal`: let
  \(k\to K\to M\) and \(k\to L\to M\) be towers with \(L/k\) Galois,
  \(T\) an affine commutative group scheme over \(k\) whose base change
  to \(L\) is a split torus, and assume that every automorphism of \(L/k\) is the restriction
  of an automorphism of \(M/K\). Then every cocharacter of \(T_K\) is the
  base change of a cocharacter of \(T\).
- `IsLargestSplitSubtorus.baseChange_of_cocharacter_surjective`: if
  \(A\to T\) is the largest split subtorus of a commutative group scheme
  \(T\) over \(k\) and every cocharacter of \(T_K\) comes from \(k\), then
  \(A_K\to T_K\) is the largest split subtorus of \(T_K\).

## Proof

Cocharacters. Let \(\eta\) be a cocharacter of \(T_K\) and \(\eta_M\) its
extension to \(M\). It is fixed by \(\operatorname{Gal}(M/K)\). Since
\(T\) splits over \(L\), extension of cocharacters from \(L\) to \(M\) is
bijective, so \(\eta_M\) comes from a cocharacter \(\nu\) over \(L\).
Every \(\sigma\in\operatorname{Gal}(L/k)\) is the restriction of some
\(\tau\in\operatorname{Gal}(M/K)\), and extension intertwines \(\sigma\)
with \(\tau\), so \(\nu\) is Galois invariant. Galois-invariant
cocharacters of a torus split by \(L\) descend to \(k\)
(`galoisInvariantLattices`), giving \(\nu_0\). Extension along the two
towers \(k\to L\to M\) and \(k\to K\to M\) agrees, and extension from
\(K\) to \(M\) is injective, so the base change of \(\nu_0\) to \(K\) is
\(\eta\).

Largest split subtorus. Let \(f\colon D\to T_K\) be a homomorphism from
a split torus \(D\cong\mathbb{G}_m^I\). Each coordinate cocharacter of
\(f\) comes from a cocharacter of \(T\), which factors through \(A\);
its base change factors through \(A_K\). The sum over the coordinates of
these factorizations is a factorization \(D\to A_K\) of \(f\), unique
because \(A_K\to T_K\) is a closed immersion.

Main statement. With \(M=K\sqcup L\), restriction
\(\operatorname{Gal}(M/K)\to\operatorname{Gal}(L/k)\) is bijective by
coprimality (`restrictNormal_bijective_of_coprime` in
`TameDescent/CoprimeTorusNorm`). Apply the two results above to the
commutative group scheme \(Z\): \(C.s\colon S\to Z\) is a maximal split
torus of \(Z\), hence its largest split subtorus, so \(S_K\to Z_K\) is
the largest split subtorus of \(Z_K\) and in particular maximal split in
\(Z_K\). Base change preserves the representation of the centralizer of
\(S\) by \(Z\) (`CentralizerDatum.isRepresentedBy_baseChange`), so the
centralizer of \(S_K\) in \(G_K\) lies in \(Z_K\), and maximal splitness
in \(Z_K\) gives maximal splitness in \(G_K\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): tori and
their character and cocharacter lattices with the Galois action, §2.5,
printed p. 86 ff. (PDF p. 117 ff.); maximal split tori of reductive
groups and their centralizers, §2.6, printed p. 92 ff. (PDF p. 123 ff.).
The preservation of maximal splitness under an extension of coprime
degree is not stated in the book; it is derived from Galois descent of
cocharacter lattices and the degree of the compositum of fields of
coprime degree. Registered text:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
