# Weak cuspidal support of genuine representations of covers of GL

`KPWeakCuspidalSupport` defines the weak cuspidal support of Kaplan, Lapid and Zou, §5.4,
and the tail condition of their Lemma 5.8. The file contains definitions only and proves
nothing about them.

## Setting

Let \(F\) be a nonarchimedean local field (instances `Field`, `ValuativeRel`,
`TopologicalSpace`, `IsNonarchimedeanLocalField`), \(n\) a natural number with
`hn : (n : F) ≠ 0`, and `hA` the proof that every element of \(\mu_n(F)\) has order
dividing \(n\). Take a family `K s` of central cocycles on \(\mathrm{GL}_s(F)\) with
coefficients in \(\mu_n(F)\), a bimultiplicative pairing `H` and an integer `c`. The covers
are the twisted cocycles
\[
  G_s = (K\,s)\cdot \mathrm{determinantTwist}(H, c),
\]
written `(K s).pointwiseMul (determinantTwist H c)`, as in `KPCuspidalSegment`. Each
`D s : LocalSplitData` gives the cover of \(\mathrm{GL}_s(F)\) its topology, and
`ε : FaithfulCoefficientCharacter` fixes the genuine character. Representations have
carriers in the universe of \(F\).

## Weak equivalence classes

`KPWeakClass hn K H c D ε` is the dependent sum over \(s\) of
`KPIrrTwistClass` for the cover \(G_s\), with its coefficient inclusion, its projection to
\(\mathrm{GL}_s(F)\), the continuity of that projection under `D s`, and `n`, `hn`, `ε`.
An element is a pair \((s,[\pi])\), where \([\pi]\) is the weak equivalence class
(Kaplan, Lapid and Zou, Definition 4.2; `IsKPWeaklyEquivalent`) of an irreducible genuine
smooth representation of \(G_s\). The tag \(s\) puts all sizes in one type, so multisets of
classes of different sizes can be added and compared. `kpWeakClassOf hn K H c D ε π hπ`
is the class \((s,[\pi])\) of an irreducible `π` of \(G_s\).

## Weak cuspidal support

In the paper (§5.4, after Proposition 5.6) a cuspidal pair \((G_\beta,\rho)\) is written as
\(\rho=(\rho_1\otimes\cdots\otimes\rho_k)_\omega\) with \(\omega\) a compatible character of
the centre and irreducible cuspidal \(\rho_i\). For irreducible \(\pi\) with cuspidal support
\((G_\beta,\rho)\), the weak cuspidal support is the multiset
\(\mathrm{WCusp}(\pi)=[\rho_1]+\cdots+[\rho_k]\) of weak equivalence classes.

`IsKPWeakCuspidalSupport hn hA K H c D ε π S`, for a genuine representation `π` of
\(G_s\) and `S : Multiset (KPWeakClass hn K H c D ε)`, asserts the existence of:

* a block shape `C` of \(s\) with `0 < C.length`;
* a map of extensions `m` from the block cocycle `blockLeviCocycle C (fun i => K (C.size i)) H c`
  to \(G_s\) over the Levi embedding of `C`;
* a character `ω` of the centre of the cover \(G_s\);
* irreducible genuine representations `ρs i` of the covers \(G_{C.size\,i}\) of the blocks;
* a genuine representation `ρ` of the covered standard Levi of `C`;

such that `ρ` is a metaplectic tensor product of the `ρs i` for `ω`
(`IsGenuineMetaplecticTensorProduct`, which includes irreducibility of `ρ`), `ρ` is
quasicuspidal on the covered Levi (`IsKPLeviQuasicuspidal`), `π` embeds into the normalized
induction `kpNormalizedInduction` of `ρ` by an injective intertwiner, and `S` is the multiset
of the classes `kpWeakClassOf (ρs i)` over all blocks `i`.

The pair `(C, ρ)` is a cuspidal pair in the sense of `KPCuspidalSupportStatement`
(Proposition 5.6): an irreducible quasicuspidal genuine representation of a covered
standard Levi whose induction contains `π`. The predicate does not choose a cuspidal pair.
It says that `S` arises from one, together with a factorization of `ρ` as a metaplectic
tensor product. In the paper `WCusp(π)` is well defined because:

* by Proposition 5.6 a cuspidal pair exists and is unique up to association;
* associated pairs have the same multiset of weak classes;
* by §4 the factors of a metaplectic tensor product are determined up to weak equivalence
  (`KPMetaplecticTensorProductFactorsStatement`).

When these facts hold for `π`, `IsKPWeakCuspidalSupport π S` holds exactly for
\(S=\mathrm{WCusp}(\pi)\). The definition itself assumes none of them.

## The tail condition

`KPJacquetTailAvoids hn hA K H c D ε π T`, for a genuine representation `π` of \(G_s\) and a
multiset `T` of weak classes, is the conjunction of two conditions:

1. no `S` with `IsKPWeakCuspidalSupport π S` satisfies `S ≤ T` (submultiset);
2. for all \(b,t>0\) with \(b+t=s\), every subquotient `σ` (`SmoothRep.IsSubquotient`) of the
   normalized Jacquet module `kpNormalizedJacquet` of `π` along `BlockShape.ofPair b t`,
   irreducible `σ₁` of \(G_b\) and `σ₂` of \(G_t\), map of extensions `m` and central
   character `ω` such that `σ` is the metaplectic tensor product of the pair
   `blockPairFamily σ₁ σ₂` for `ω`, and every `S` with `IsKPWeakCuspidalSupport σ₂ S`,
   we have `¬ S ≤ T`.

This is the condition of Kaplan, Lapid and Zou, Lemma 5.8, for one factor \(\pi_i\) with
\(T=\sum_{j>i}\mathrm{WCusp}(\pi_j)\):

* the compositions \(\beta_i=(b_{i1},b_{i2})\) of \(r_i\) with at most two blocks are the
  one-block composition, which is part 1 with \(\sigma_2=\pi_i\), and the two-block
  compositions, which are part 2;
* an irreducible subquotient \(\sigma=(\sigma_1\otimes\sigma_2)_{\omega_i}\) of the Jacquet
  module is expressed by `IsSubquotient` together with `IsGenuineMetaplecticTensorProduct`
  for irreducible `σ₁` and `σ₂`; the latter already forces `σ` to be irreducible.

Every factorization and every weak cuspidal support is quantified universally. Since the
factors are unique up to weak equivalence and the weak cuspidal support is unique when it
exists, this matches the paper's condition \(\mathrm{WCusp}(\sigma_2)\not\le T\).
`KPProductMultiplicityOneStatement` uses the condition with `T` the sum of weak cuspidal
supports of the later factors.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*,
Represent. Theory 27 (2023): Definition 4.2, §5.4 (Proposition 5.6 and the definition of
\(\mathrm{WCusp}\)) and Lemma 5.8.
