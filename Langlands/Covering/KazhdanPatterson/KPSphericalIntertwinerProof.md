# Proof of the spherical intertwiner formula

This module proves `KPSphericalIntertwinerStatement` (module
`Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerStatement`) as
the theorem `kpSphericalIntertwiner`. This is Kazhdan–Patterson
Proposition I.2.4 (D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), p. 63, PDF p. 30, with proof on pp. 63–65,
PDF pp. 30–32).

Let \(F\) be a nonarchimedean local field with a primitive \(n\)-th root of
unity and \(|n|_F=1\). Let \(H\) be the Hilbert symbol or its inverse, and
take the parameter-\(c\) Kazhdan–Patterson cover of \(\mathrm{GL}_r(F)\).
Take a canonical tame inducing datum \(P\) with unramified normalized
central character, and a lift \(g\in K^*\) of the permutation matrix of
\(w\). Assume \(|\chi_{ij}(\pi)|<1\) at a uniformizer \(\pi\) for every root
\((i,j)\) inverted by \(w\). Let \(\mu_F\) be an additive Haar measure on
\(F\) and put \(m=\mu_F(\mathcal O_F)\). Let \(\mu\) be the Haar measure on
the lifted inversion subgroup of \(g\) that gives its integral subgroup
mass \(m^{\ell(w)}\) (`IsKPIntertwiningHaarMeasure`). Then every map \(I\)
realized by the standard integral with respect to \(\mu\)
(`HasKPIntertwiningIntegral`) sends the normalized spherical vector
\(v_0(P)\) to
\[
 \Bigl(\prod_{(i,j)\in\mathrm{Inv}(w)}m\,
   \frac{E(|\cdot|_F\chi_{ij})}{E(\chi_{ij})}\Bigr)\,v_0(Q),
\]
where \(Q\) is the Weyl transport of \(P\) by \(g\). The normalization of
\(\mu\) matters: rescaling \(\mu\) alone rescales \(I\) and leaves the
product unchanged.

The proof follows the source. It reduces to simple reflections by
induction on the length, and evaluates the rank-one integral on spherical
vectors (module `Langlands.Covering.KazhdanPatterson.KPSphericalRankOne`).
Then the uniqueness in Lemma I.1.3 identifies \(I\,v_0(P)\) with a multiple
of \(v_0(Q)\). It differs from the source in two respects:

- Convergence is not reproved. The realizations of the standard integrals
  come from `exists_hasKPIntertwiningIntegral_simple` and
  `exists_hasKPIntertwiningIntegral_coordinate`, used in the proof of
  `kpIntertwiningConvergence`.
- The induction runs over the value at \(1\) of every vector fixed by
  \(K^*\), not only over \(v_0\).

## Inversion sets

Let \(s=(k\,k')\) with \(k'=k+1\), and suppose \(s\) is a right descent of
\(ws\), that is \((ws)(k')<(ws)(k)\).

- `simpleReflection_mem_permutationInversions_mul`: \(s\) maps every root
  inverted by \(w\) to a root other than \((k,k')\) inverted by \(ws\).
- `prod_permutationInversions_mul_simpleReflection`: a product over the
  roots inverted by \(ws\) is the factor at \((k,k')\) times the product
  over the roots \((i,j)\) inverted by \(w\) of the factors at
  \((s(i),s(j))\). This is the disjoint decomposition of the inversion set
  on p. 63 of the source.

## Weyl twists

Let \(g\) lie over the permutation matrix of \(w\).

- `torusUnits_torusPermutationConj`: conjugation by \(g\) permutes the
  diagonal coordinates of the covered torus by \(w\).
- `kpTameInducingSubgroup_comap_torusPermutationConj`: therefore the tame
  inducing subgroup is stable under it (by `comp_mem_scalarPiSubgroup`).
- `KPPrincipalSeriesCharacter.IsCanonicalTame.weylTwist`: if moreover
  \(g\in K^*\), the Weyl pullback of a canonical tame datum is canonical
  tame, since conjugation by \(g\) preserves \(K^*\).
- `IsKPUnramifiedCentralCharacter.kpWeylTwist`: the Weyl twist preserves
  the unramified condition (by `kpTorusPowerSection_weyl`).
- `IsKPNormalizedCentralCharacter.kpWeylTwist`: the Weyl twist preserves
  the normalized condition, since elements of the ambient centre are fixed
  by conjugation.
- `KPPrincipalSeriesCharacter.centralCharacter_continuous`: the central
  character of an inducing datum is continuous.
- `map_mem_fixedVectors_of_intertwiner`: intertwiners preserve fixed
  vectors.

## The factors

- `kpSphericalRankOneFactor mass π χ` is
  \(\mathrm{mass}\cdot(1-q^{-1}\chi(\pi))/(1-\chi(\pi))\), where \(q\) is
  the residue cardinality.
- `kpSphericalIntertwiningScalar_eq_prod`: if every \(\chi_{ij}\) is
  trivial on the integral units and \(\pi\) has order one, then
  `kpSphericalIntertwiningScalar` is the product of these rank-one factors
  over the inversion set. For such \(\chi\), `kpInverseTateFactor` gives
  \(E(\chi)=1-\chi(\pi)\) (`kpInverseTateFactor_of_unramified`). Since
  \(|\pi|_F=q^{-1}\) and units have absolute value \(1\), it also gives
  \(E(|\cdot|_F\chi)=1-q^{-1}\chi(\pi)\).
- `kpRootDiagonal_mem_unitGroup`: the coroot of an integral unit has
  integral unit entries. So an unramified central character has root
  characters trivial on the integral units.

## Induction on the length

`KPPrincipalSeriesCharacter.scalarValue_one_of_hasKPIntertwiningIntegral_one`
treats the identity permutation. The integral is over the lift of the
trivial unipotent group, so \(S_{If}(1)=S_f(g^{-1})=S_f(1)\) for \(g\in K^*\)
and \(f\) fixed by \(K^*\).

`scalarValue_one_of_hasKPIntertwiningIntegral_spherical` concerns:

- a canonical tame datum \(P\);
- \(g\in K^*\) over the permutation matrix of \(w\), with
  \(|\chi_{ij}(\pi)|<1\) on the inversion set;
- a map \(I\) realized by the standard integral for the coordinate measure
  `kpInversionMeasure` of \(\mu_F\);
- a vector \(f\) fixed by \(K^*\).

It states
\[
 S_{If}(1)=\Bigl(\prod_{(i,j)\in\mathrm{Inv}(w)}
   m\,\frac{1-q^{-1}\chi_{ij}(\pi)}{1-\chi_{ij}(\pi)}\Bigr)S_f(1).
\]
The proof is by strong induction on the length. Assume \(w\neq1\).

1. Choose a right descent \(s=(k\,k')\) of \(w\) (`exists_descent`) and
   write \(w=w_1s\) with \(\ell(w)=\ell(w_1)+1\).
2. Let \(g_2\) be the cocycle section over the permutation matrix of
   \(s\). It lies in \(K^*\) (`lift_baseElement_permutation`), and so does
   \(g_1=gg_2^{-1}\).
3. The hypothesis gives the power root condition for \(w\)
   (`powerRootCondition_of_norm`).
   `exists_hasKPIntertwiningIntegral_simple` realizes the integral of
   \(g_2\) on \(P\) as \(I_2\).
   `exists_hasKPIntertwiningIntegral_coordinate` realizes the integral of
   \(g_1\) on the Weyl pullback \(P_2\) of \(P\) by \(g_2\) as \(I_1\)
   (with `powerRootCondition_weylTwist`).
4. `hasKPIntertwiningIntegral_comp_succ` composes these.
   `HasKPIntertwiningIntegral.unique` identifies \(I\) with the composite,
   which is the source's \(I_w=I_{ws}I_s\).
5. The rank-one factor at \((k,k')\) comes from
   `scalarValue_one_of_hasKPIntertwiningIntegral_simple`, applied to
   \(I_2\) and \(f\).
6. The induction hypothesis applies to \(P_2\), \(g_1\), \(I_1\) and
   \(I_2f\). Here \(P_2\) is canonical tame, \(I_2f\) is fixed by
   \(K^*\), and \(\chi^{P_2}_{ij}=\chi^P_{s(i)s(j)}\) by
   `kpRootPowerCharacter_weylTwist`.
7. `prod_permutationInversions_mul_simpleReflection` assembles the
   factors.

## Proposition I.2.4 for one cover

`kpSphericalIntertwinerAtCover_of_unramified` proves
`KPSphericalIntertwinerAtCover`. It assumes Lemma I.1.3 for the cover
(`KPUnramifiedPrincipalSeriesAtCover`), and two properties of \(H\):

- integral units pair trivially (`hunit`);
- an element whose order is not divisible by \(n\) pairs nontrivially with
  some integral unit (`htest`).

The proof runs as follows.

1. The Weyl pullback \(Q\) is canonical tame, and its central character
   is unramified, normalized and continuous.
2. Lemma I.1.3 applied to \(P\) and \(Q\) gives the unique vectors
   \(v_0(P)\) and \(v_0(Q)\) fixed by \(K^*\) with scalar value \(1\) at
   the identity.
3. The supplied Haar measure is the coordinate measure
   (`eq_kpInversionMeasure`). The induction gives \(S_{Iv_0(P)}(1)=a\),
   where \(a\) is the product of the rank-one factors, and \(a\) is the
   scalar of the statement by `kpSphericalIntertwiningScalar_eq_prod`.
4. The vector \(y=I\,v_0(P)+(1-a)\,v_0(Q)\) is fixed by \(K^*\) with
   scalar value \(1\) at the identity. So \(y=v_0(Q)\) by uniqueness,
   that is \(I\,v_0(P)=a\,v_0(Q)\).

## The Hilbert symbol and the statement

The properties of \(H\) are proved in private lemmas from
`hilbertPairing_unit_iff` (module
`Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame`). For \(n\)
nonzero in the residue field, that result says that \(a\in F^\times\)
pairs trivially with all units of order zero exactly when \(n\) divides
the order of \(a\).

- If \(|n|_F=1\), then \(n\) is a unit of \(\mathcal O_F\), so it is
  nonzero in the residue field.
- Integral units pair trivially, since they have order zero.
- For \(a\) whose order is not divisible by \(n\), the result gives a unit
  \(u\) with \((a,u)_n\neq1\). Skew symmetry
  (`KTheory.hilbertNormResidue_mul_swap`) then gives \((u,a)_n\neq1\). The
  proof transfers divisibility from the order used there (`orderHom`) to
  `FML.ord`, by writing \(a\) as an integral unit times the \(n\)-th power
  of a power of the local uniformizer.

Both properties pass to the inverse pairing. `kpSphericalIntertwiner`
writes \(r=m+1\) and applies `kpSphericalIntertwinerAtCover_of_unramified`
to the cover of the statement. Lemma I.1.3 comes from
`kpUnramifiedPrincipalSeries` (module
`Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesProof`).
