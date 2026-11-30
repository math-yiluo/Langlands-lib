# The commutator duality of a special pair

This module formalizes parts (4), (5) ((3.9d)–(3.9h)), (6) (without
(3.10)) and (8) of Kaplan, Lapid and Zou's Lemma 3.9. Part (4) and
part (6) are first proved for an arbitrary subgroup with central
commutators. Let \(G\) be a group and \(A\), \(M\) subgroups of \(G\).
These general results assume `hAc : A ≤ center G` and
`hM : ∀ g : G, ∀ n ∈ M, ⁅g, n⁆ ∈ A`. Each result below states any further
hypotheses: \(Z_G(M)\) of finite index, an injective homomorphism
\(j\colon A\to\mathbb C^\times\), or \(A\) finite and cyclic. The last
section assumes a special pair `h : IsSpecialPair A H N`; for
\(N'\le N\), \(M=N'\) then satisfies `hM` and \(Z_G(N')\) has finite
index. For a subgroup \(S\), \(Z_G(S)\) is
`centralizer (S : Set G)`. \(Z_M(G)=M\cap Z(G)\) appears as
`(center G).subgroupOf M`. `Subgroup.relIndex K M` is \([M:M\cap K]\).

## A counting lemma

`finite_and_bijective_of_injective`: let \(X\), \(Y\) be groups with
\(X\) finite, and let \(f\colon X\to\operatorname{Hom}(Y,\mathbb
C^\times)\), \(g\colon Y\to\operatorname{Hom}(X,\mathbb C^\times)\) be
injective homomorphisms. Then \(Y\) is finite, \(|X|=|Y|\), and \(f\),
\(g\) are bijective. Injectivity into a commutative group makes \(X\) and
\(Y\) commutative. Mathlib's `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`
gives \(|\operatorname{Hom}(X,\mathbb C^\times)|=|X|\), using
`hasEnoughRootsOfUnity_complex` of the module `HeisenbergLagrangian`.
\(Y\) is finite because it injects into the finite group
\(\operatorname{Hom}(X,\mathbb C^\times)\). The two injections then give
\(|X|\le|Y|\le|X|\).

## The commutator homomorphisms

Assume `hAc` and `hM`.

- `mixedCommutatorLeft hAc hM g : M →* A` is \(n\mapsto[g,n]\), and
  `mixedCommutatorRight hAc hM n : G →* A` is \(g\mapsto[g,n]\). They are
  homomorphisms because the commutators are central
  (`commutatorElement_mul_right_eq_mul_conj`,
  `commutatorElement_mul_left_eq_conj_mul` of Mathlib).
- `normal_centralizer_of_commutator_mem`: \(Z_G(M)\) is normal. For
  \(n\in M\), \(g^{-1}ng=[g^{-1},n]\,n\) with \([g^{-1},n]\) central.
- `commutatorElement_mem_centralizer`: every commutator \([g,g']\) of
  \(G\) centralizes \(M\), since \(g\mapsto[g,n]\) maps it to a
  commutator in the abelian group \(A\).
- `pow_card_mem_centralizer`, `pow_card_mem_center`: \(g^{|A|}\in
  Z_G(M)\) for \(g\in G\), and \(n^{|A|}\in Z(G)\) for \(n\in M\). Here
  \(|A|\) is `Nat.card A`, which is \(0\) for infinite \(A\).
- `quotient_centralizer_mul_comm`, `exponent_quotient_centralizer_dvd`:
  \(G/Z_G(M)\) is commutative of exponent dividing \(|A|\).
  `quotient_center_subgroupOf_mul_comm`,
  `exponent_quotient_center_subgroupOf_dvd`: the same for
  \(M/Z_M(G)\). The first two take the normality of \(Z_G(M)\) as an
  instance argument.

## Part (4): the pairing and its duality

Fix a homomorphism \(j\colon A\to\mathbb C^\times\).

- `mixedPairingLeft hAc hM j : G →* (M →* ℂˣ)` and
  `mixedPairingRight hAc hM j : M →* (G →* ℂˣ)` are
  \((g,n)\mapsto j[g,n]\) as functions of \(g\) and of \(n\). The first
  is trivial on \(Z_G(M)\) and the second on \(M\cap Z(G)\)
  (`mixedPairingLeft_eq_one_of_mem`, `mixedPairingRight_eq_one_of_mem`).
  For injective \(j\) these are exactly the kernels
  (`mixedPairingLeft_eq_one_iff`, `mixedPairingRight_eq_one_iff`).
- `quotientPairing hAc hM j`, for \(Z_G(M)\) normal (instance argument),
  is the induced homomorphism
  \(G/Z_G(M)\to\operatorname{Hom}(M/Z_M(G),\mathbb C^\times)\);
  `quotientPairing_mk` computes it on classes. For injective \(j\) it is
  injective (`quotientPairing_injective`), and so is its flip
  \(M/Z_M(G)\to\operatorname{Hom}(G/Z_G(M),\mathbb C^\times)\)
  (`quotientPairing_flip_injective`).
- `quotientPairing_bijective`: if moreover \(Z_G(M)\) has finite index,
  both maps are bijective, by the counting lemma. This is the Pontryagin
  duality of part (4), with values in \(\mathbb C^\times\).
- `index_centralizer_eq_relIndex_center`: under the same hypotheses
  (normality now follows from `hAc` and `hM`), \([G:Z_G(M)]=[M:Z_M(G)]\).
- `exists_mixedPairingLeft_eq`: every character of \(M\) trivial on
  \(M\cap Z(G)\) is \(n\mapsto j[g,n]\) for some \(g\in G\).
  `exists_mixedPairingRight_eq`: every character of \(G\) trivial on
  \(Z_G(M)\) is \(g\mapsto j[g,n]\) for some \(n\in M\). Both assume
  \(j\) injective and \(Z_G(M)\) of finite index.
- For \(A\) finite and cyclic and \(Z_G(M)\) of finite index, an
  injective \(j\) exists (`exists_injective_units_complex` of the module
  `HeisenbergLagrangian`). Then `exists_commutator_eq_left`: every
  homomorphism \(\varphi\colon M\to A\) trivial on \(M\cap Z(G)\) is
  \(n\mapsto[g,n]\) for some \(g\in G\); `exists_commutator_eq_right`:
  every homomorphism \(G\to A\) trivial on \(Z_G(M)\) is \(g\mapsto[g,n]\)
  for some \(n\in M\); and `finiteIndex_center_subgroupOf`: \(Z_M(G)\)
  has finite index in \(M\). These are the \(A\)-valued forms of part
  (4).

## Part (6) in general

`exists_conjCharacter_eq_iff`: assume `hAc`, `hM`, \(Z_G(M)\) of finite
index, \(A\le M\) and \(M\) normal (instance argument; it also follows
from `normal_of_commutator_mem_le` of the module `HeisenbergLagrangian`).
Let \(\chi\) be a character of \(M\) whose restriction to \(A\) is
injective. Then a character \(\psi\) of \(M\) is a conjugate
`conjCharacter χ g` \((y\mapsto\chi(gyg^{-1}))\) exactly when \(\psi\)
agrees with \(\chi\) on \(M\cap Z(G)\). Conjugates agree with \(\chi\) on
central elements (`conjCharacter_apply_of_mem_center`). Conversely,
\(\psi\chi^{-1}\) is trivial on \(M\cap Z(G)\), so
`exists_mixedPairingLeft_eq` with \(j=\chi|_A\) writes it as
\(\chi([g,\cdot])\). Since \(gyg^{-1}=[g,y]\,y\)
(`conjNormal_eq_inclusion_mul`), \(\chi(gyg^{-1})=\chi([g,y])\chi(y)
=\psi(y)\). The finiteness or cyclicity of \(A\) is not used.

## Special pairs

Let `h : IsSpecialPair A H N` (module `SpecialPair`) and \(M\le N\).

- `IsSpecialPair.commutator_mem_of_le`: \(M\) satisfies `hM`.
  `IsSpecialPair.finiteIndex_centralizer`: \(Z_G(M)\) has finite index,
  since it contains \(H\).
- `IsSpecialPair.characterStabilizer_eq_centralizer` and
  `IsSpecialPair.le_centralizer_of_injective` (part (6)): if \(A\le M\),
  \(M\) is normal, and \(\chi\) is a character of \(M\) faithful on \(A\),
  then the stabilizer \(G_\chi\) (`characterStabilizer`) is \(Z_G(M)\),
  and \(M\) is abelian. These specialize
  `characterStabilizer_eq_centralizer` and `le_centralizer_of_injective`
  of the module `HeisenbergLagrangian` (with \(N:=G\), \(L:=M\)).
- `IsSpecialPair.exists_conjCharacter_eq_iff` (part (6)): under the same
  hypotheses and `hAc`, the conjugates of \(\chi\) are the characters of
  \(M\) that agree with \(\chi\) on \(M\cap Z(G)\).
- `IsSpecialPair.subgroupOf` (part (8)): if a subgroup \(G'\) contains
  \(H\) or \(N\), then \((H\cap G',N\cap G')\) is a special pair in
  \(G'\) for \(A\cap G'\) (all as `subgroupOf G'`). It uses neither the
  centrality nor the finiteness of \(A\). In either case \(H\cap N\le
  G'\). An element \(x\in G'\) centralizing \(H\cap N\) is \(x=ny\) with
  \(n\in N\), \(y\in H\), and the factor not assumed to lie in \(G'\) is
  \(y=n^{-1}x\) or \(n=xy^{-1}\), so both factors lie in \(G'\).

The following assume in addition that \(A\) is central, finite and
cyclic.

- `IsSpecialPair.index_centralizer_eq_relIndex_center` (part (4)):
  \([G:Z_G(M)]=[M:Z_M(G)]\).
- `IsSpecialPair.index_center_sup_eq` ((3.9d), as an equality of
  orders): \([G:Z(N)H]=[N:Z_N(G)]\). This is part (4) for \(M=N\)
  together with \(Z_G(N)=Z(N)H\) (`IsSpecialPair.centralizer_right_eq`,
  (3.9c)).
- `IsSpecialPair.index_sup_eq` ((3.9e), as equalities of orders):
  \([G:NH]=[Z(N):Z_{Z(N)}(G)]=[N\cap H:Z_{N\cap H}(G)]\). This is part
  (4) for \(M=Z(N)\) and \(M=H\cap N\), with \(Z_G(Z(N))=NH\)
  (`IsSpecialPair.centralizer_center_eq`, (3.9b)) and
  \(Z_G(H\cap N)=NH\) (the definition).
- `IsSpecialPair.center_eq` ((3.9f)): \(Z(N)=Z_N(G)(N\cap H)\), written
  \((N\cap Z(G))\sqcup(H\cap N)\) with \(Z(N)\) viewed in \(G\). Let
  \(z\in Z(N)\). The homomorphism \(g\mapsto[g,z]\) is trivial on
  \(NH=Z_G(H\cap N)\), since \(z\) commutes with \(N\) and with \(H\). By
  `exists_commutator_eq_right` for \(M=H\cap N\), there is \(m\in H\cap
  N\) with \([g,z]=[g,m]\) for all \(g\). Then \(zm^{-1}\) is central in
  \(G\), and \(z=(zm^{-1})m\). The reverse inclusion uses
  `IsSpecialPair.inf_le_centralizer_right`.
- `IsSpecialPair.centralizer_right_eq_sup_center` ((3.9g)):
  \(Z_G(N)=Z_N(G)H\), from (3.9c) and (3.9f).
- `IsSpecialPair.center_eq_sup` ((3.9h)): \(Z(G)=Z_N(G)Z_H(G)\). A
  central \(z\) lies in \(Z_G(N)=Z_N(G)H\); writing \(z=ay\) with \(a\in
  N\cap Z(G)\) and \(y\in H\), the factor \(y=a^{-1}z\) is central.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659),
§3.3, Lemma 3.9, printed p. 1050 (PDF p. 10), with its proof on printed
pp. 1050–1051 (PDF pp. 10–11). There \(G\) is an \(A\)-covering of an
\(\ell\)-group \(\underline G\) for a finite cyclic central \(A\), and
\(N'\) is a subgroup of \(N\). Part (4) states that the commutator
defines a non-degenerate bimultiplicative pairing
\(G/Z_G(N')\times N'/Z_{N'}(G)\to A\), so that both groups are finite
abelian of exponent dividing \(|A|\) and in Pontryagin duality. The
proof calls part (4) straightforward and notes that \(G/Z_G(N')\) is
finite since \(H\le Z_G(N')\). It derives (3.9d) and (3.9e) from part
(4), (3.9b), (3.9c) and (3.8), (3.9f) from (3.9e), (3.9g) from (3.9c) and
(3.9f), and (3.9h) from (3.9g). Part (6) follows there from
\([N,G]\subset A\), \(\chi^g\chi^{-1}=\chi([g,\cdot])\), and the
isomorphism \(G/Z_G(N')\to\operatorname{Hom}(N'/Z_{N'}(G),A)\),
\(g\mapsto[g,\cdot]\). Part (8) is called straightforward.

The proofs here are derived. The following points differ from the
source.

- As in the module `SpecialPair`, the statements are algebraic, the
  covering map is the quotient by \(A\), and no topology is used.
- Part (4) is proved for any subgroup \(M\) with central commutators
  \([g,n]\in A\) (\(n\in M\)), not only for \(N'\le N\). Its duality is
  stated for \(\mathbb C^\times\)-valued pairings through an injective
  \(j\colon A\to\mathbb C^\times\), which exists for finite cyclic
  \(A\). The \(A\)-valued statements are the surjectivity results
  `exists_commutator_eq_left` and `exists_commutator_eq_right`.
- (3.9d) and (3.9e) are stated as equalities of orders, not as
  isomorphisms with Pontryagin duals. The source's \(Z(N)/Z_N(G)\) in
  (3.9e) appears as \([Z(N):Z(N)\cap Z(G)]\); the two denominators
  agree because \(Z_N(G)=N\cap Z(G)\) lies in \(Z(N)\).
- (3.9f) is proved directly from the surjectivity in part (4), not by
  comparing orders through (3.9e).
- In part (6) the source's genuine character is a character of \(N'\)
  whose restriction to \(A\) is injective. The \(G\)-orbit of \(\chi\)
  consisting of the characters extending \(\psi=\chi|_{Z_{N'}(G)}\) is
  stated as: \(\psi'\) is a conjugate of \(\chi\) if and only if \(\psi'\)
  agrees with \(\chi\) on \(N'\cap Z(G)\). The equality of categories
  (3.10) is not formalized here.
- Part (8) is stated once for a subgroup \(G'\) containing \(H\) or
  \(N\), with the pair \((H\cap G',N\cap G')\). When \(H\le G'\) this is
  the source's \((H,N\cap G')\), and when \(N\le G'\) it is
  \((H\cap G',N)\).
- Part (7) is not formalized here.
