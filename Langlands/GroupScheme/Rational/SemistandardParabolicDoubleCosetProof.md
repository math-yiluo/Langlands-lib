# Proof of the semistandard double-coset comparison

`Langlands.GroupScheme.semistandardParabolicDoubleCoset` proves
[`SemistandardParabolicDoubleCosetStatement`](SemistandardParabolicDoubleCosetStatement.md).

## Bringing one semistandard triple to standard form

Fix a generic cocharacter \(\nu\) of the maximal split torus \(A_0\)
(`IsSplitTorus.exists_genericCocharacter`). The private lemma
`exists_standard_parabolic_and_weyl_subgroup` treats one semistandard
triple \(p\) at a time.

`semistandardSpectralDynamicCoverage` presents the parabolic of \(p\) and
its Levi as the dynamic parabolic and the dynamic centralizer of a
cocharacter \(\xi\) of \(A_0\). The closed dominant chamber theorem
`HasRelativeRootSystem.exists_normalizerPoint_dominant`, applied to the
relative root system `relativeRootSystem`, supplies a rational normalizer
point \(a\). The transported cocharacter \(\zeta = a\cdot\xi\) then pairs
nonnegatively with every positive relative root for \(\nu\). Let \(J\) be the
set of simple roots on which \(\zeta\) vanishes (`simpleRootFace`). By
`isStandardCocharacter_simpleRootFace`, \(\zeta\) is a standard cocharacter
for \(J\). `standardCocharacter` then identifies the dynamic parabolic and
dynamic Levi of \(\zeta\) with `standardParabolic i ν J` and
`standardLevi i ν J`.

The cocharacter of \(\zeta\) is that of \(\xi\) followed by conjugation by
\(a\) (`groupHom_cocharacterAut_comp`). Functoriality of dynamic subgroups
(`Dynamic.parabolic_eq_comap_of_iso` and
`Dynamic.centralizer_eq_comap_of_iso`) shows that the parabolic and the
Levi of \(p\) are the preimages of the two standard groups under
conjugation by \(a\). On rational points this gives
\(P = a^{-1} P_J a\).

For the Weyl subgroup, let \(n\) be a normalizer point. The torus
centralizer lies in the dynamic Levi
(`torusCentralizer_le_dynamicCentralizer`), so
`mk_mem_semistandardLeviRelativeWeylSubgroup_iff` makes membership of
\([n]\) in \(W_M\) equivalent to membership of \(n\) in the Levi of \(p\).
After conjugation by \(a\) this is membership of \(a n a^{-1}\) in the
standard Levi. `IsSplitSubtorus.mem_standardParabolicPoints_iff` makes that
equivalent to membership of \([a][n][a]^{-1}\) in
`standardRelativeWeylGroup i ν J`. Every element of the relative Weyl group
is the class of a normalizer point, so \(W_M = [a]^{-1} W_J [a]\).

## Transporting the double cosets

The private equivalence `translateDoubleCosets` takes subgroups
\(H = a^{-1}H'a\) and \(K = b^{-1}K'b\) of a group. It sends the double coset
\(HxK\) to \(H'(axb^{-1})K'\), using `Quotient.congr` with the bijection
\(x \mapsto a x b^{-1}\).

Bring \(p\) and \(q\) to standard form by normalizer points \(a\) and \(b\),
with faces \(J\) and \(K\). The final equivalence has three parts:

1. translation by the Weyl classes \([a],[b]\), from
   \(W_M\backslash W_G/W_L\) to \(W_J\backslash W_G/W_K\);
2. the standard comparison
   \(W_J\backslash W_G/W_K \simeq P_J\backslash \mathbf G(k)/P_K\), the last
   component of `standardParabolicPointsStatement_proof`
   (see [`StandardParabolicPointsProof`](StandardParabolicPointsProof.md));
3. the inverse of translation by \(a,b\), from
   \(P_J\backslash \mathbf G(k)/P_K\) to \(P\backslash \mathbf G(k)/Q\).

On the class of a normalizer point \(n\), part 1 gives the class of
\([a][n][b]^{-1} = [anb^{-1}]\). Part 2 sends that to \(P_J (anb^{-1}) P_K\),
and the translation in part 3 sends \(PnQ\) to the same double coset.
Since that translation is injective, the composite sends \(W_M[n]W_L\) to
\(PnQ\).

## Sources

The standard comparison is the form in Borel–Tits, *Groupes réductifs*
(1965), Corollary 5.20 (printed p. 102, PDF p. 49). The transport gives
the comparison for the semistandard parabolics in Renard, *Représentations
des groupes réductifs p-adiques*, French edition of 9 July 2026, V.4.5 Lemma
(printed p. 119, PDF p. 125), including the case where their Levi factors
are themselves standard.
