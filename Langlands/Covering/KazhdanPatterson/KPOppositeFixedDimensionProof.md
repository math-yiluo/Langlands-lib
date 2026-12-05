# Equal fixed-vector dimensions for the inductions from a parabolic and its opposite

The theorem `Langlands.KazhdanPatterson.kpOppositeFixedDimension` proves
`KPOppositeFixedDimensionStatement.{u}` from
`Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements`.

Let \(F\) be a nonarchimedean local field, \(\tilde G\) the central extension of
\(GL_r(F)\) by the \(n\)-th roots of unity attached to a cocycle \(\sigma\), with the topology
of an open local splitting `D` and \((n:F)\neq 0\), and let \(\varepsilon\) be a faithful
character of the group of \(n\)-th roots of unity (`FaithfulCoefficientCharacter`). Let \(B\)
be a block shape with covered parabolic \(\tilde P\) (`kpParabolicTriple`), covered opposite
parabolic \(\tilde P^-\) (`kpOppositeParabolicTriple`) and covered Levi \(\tilde M\), and let
\(\tau\) be an admissible genuine smooth complex representation of \(\tilde M\) with coefficient
character \(\varepsilon\): an object of `KPGenuineLeviSmoothRep σ D.topology ε B`, on which
every root of unity \(\zeta\) of the coefficient group, viewed in \(\tilde M\), acts by the
scalar \(\varepsilon(\zeta)\), and which satisfies `SmoothRep.IsAdmissible`. The normalized
inductions are `kpNormalizedInduction σ D hn ε B` and
`kpOppositeNormalizedInduction σ D hn ε B`. Then every neighbourhood \(N\) of the identity of \(\tilde G\)
contains a compact open subgroup \(K\) such that the \(K\)-fixed vectors of the normalized
inductions \(i(\tau)\) along \(\tilde P\) and \(\bar i(\tau)\) along \(\tilde P^-\) are
finite dimensional of the same dimension.

## Strategy

For subgroups \(H,L\) write \(H\vee L\) for the subgroup they generate (`H ⊔ L` in Lean). When
\(H\) normalizes \(L\), \(H\vee L\) is the set product \(HL\); in general the set product need not
be a subgroup.

The subgroup \(K\) is the image under the open splitting of a deep principal congruence
subgroup \(K(a)\) of \(GL_r(F)\). It is normalized by the preimage \(K_0\) of \(GL_r(\mathcal O)\)
in \(\tilde G\), and \(\tilde G=\tilde PK_0=\tilde P^-K_0\). By
`Langlands.Representation.Induction.NormalLevelFixedVectors`, the \(K\)-fixed vectors of
either induction are the functions on the right cosets of \((\tilde P\cap K_0)\vee K\), resp.
\((\tilde P^-\cap K_0)\vee K\), in \(K_0\) (here equal to the set products
\((\tilde P\cap K_0)K\) and \((\tilde P^-\cap K_0)K\), since \(K_0\) normalizes \(K\)), with
values in the vectors fixed by the intersection of the parabolic with \(K\). Both of these
spaces of vectors equal \(\tau^{\tilde M\cap K}\), which is finite dimensional by
admissibility. The two coset spaces have the same size: they correspond to the cosets of
\((P\cap GL_r(\mathcal O))\vee K(a)\) and of \((P^-\cap GL_r(\mathcal O))\vee K(a)\) in
\(GL_r(\mathcal O)\), and inverse transpose exchanges these.

## Facts on `GL_r(F)`

In namespace `Langlands.GeneralLinear`:

- `map_inverseTranspose_comm`, `inverseTranspose_mem_integralRange_of_mem`,
  `inverseTranspose_mem_rankPrincipalLevel`, `map_inverseTranspose_eq_self`: inverse transpose
  commutes with reduction maps, so it preserves \(GL_r(\mathcal O)\) and every principal
  congruence subgroup `rankPrincipalLevel F r a`, in every rank.
- `BlockShape.map_inverseTranspose_parabolic`: inverse transpose maps the block parabolic \(P\)
  onto the opposite block parabolic \(P^-\).
- `BlockShape.eq_one_of_mem_parabolic_of_mem_oppositeUnipotent`: \(P\cap U^-=1\).
- `BlockShape.exists_parabolic_mul_integralRange` and
  `exists_oppositeParabolic_mul_integralRange`: the Iwasawa decompositions
  \(GL_r(F)=P\,GL_r(\mathcal O)=P^-GL_r(\mathcal O)\), from the upper triangular Iwasawa
  decomposition `Iwasawa.exists_mul_upperTriangular` and inverse transpose.
- `BlockShape.rankPrincipalLevel_iwahori_factor`: for \(a>0\), every element of \(K(a)\) is a
  product \(l\,m\,u\) of elements of \(K(a)\cap U^-\), \(K(a)\cap M\), \(K(a)\cap U\), from
  `principalLevelSubgroup_iwahoriProduct_surjective` (rank zero is trivial).
- `BlockShape.relIndex_parabolic_sup_rankPrincipalLevel`: the relative indices of
  \((P\cap GL_r(\mathcal O))\vee K(a)\) and \((P^-\cap GL_r(\mathcal O))\vee K(a)\) in
  \(GL_r(\mathcal O)\) agree, since the injective map inverse transpose carries the first
  configuration onto the second (`Subgroup.relIndex_map_map_of_injective`).

## Fixed vectors of the inducing representation

`Langlands.ClosedSemidirect.levelFixed_inducingRepresentation_eq`: for a closed semidirect
triple \(P=U\rtimes M\), let \(\chi\) be a `ClosedSemidirect.Character`: a locally constant
complex character of \(U\) invariant under conjugation by \(M\), so that its inflation
\(um\mapsto\chi(u)\) is a character of \(P\) (`Character.inflation`). Let \(K\) be compact open
such that the \(M\)-part of every element of \(P\cap K\) lies in \(K\) and the inflation of
\(\chi\) is trivial on \(P\cap K\). Then the vectors of the inducing representation
\(um\mapsto\chi(u)\,\delta^{1/2}(m)\rho(m)\) of \(P\) fixed by \(P\cap K\) are the vectors of
\(\rho\) fixed by \(M\cap K\). The modulus factor is \(1\) on the compact subgroup \(M\cap K\)
(`halfModulus_eq_one_of_mem_compactOpen`). The final argument applies this to the trivial
radical character.

## The level on the cover

In namespace `Langlands.KazhdanPatterson`:

- `kpIntegralPreimage σ` is \(K_0\), the preimage of \(GL_r(\mathcal O)\); it is compact
  because the projection is proper (`isProperMap_projection`), and it contains the kernel of
  the projection.
- `kpRankLevel σ D a` is the image of \(K(a)\cap\operatorname{dom}D\) under the splitting
  `D.lift`; it is open and compact (`isOpen_kpRankLevel`, `isCompact_kpRankLevel`), and
  `kpRankOpenSubgroup` packages it as an open subgroup. When \(K(a)\) lies in the domain of
  the splitting, its image under the projection is \(K(a)\) (`map_kpRankLevel`).
- `IsKPRankLevel σ D hn B a` records that \(a>0\), \(K(a)\) lies in the domain of the
  splitting, the splitting agrees on \(K(a)\cap U\) and \(K(a)\cap U^-\) with the canonical
  lifts `kpRadicalSection` and `kpOppositeRadicalSection` of the two radicals, and the lifted
  level is normalized by \(K_0\).

**`exists_isKPRankLevel`.** For every neighbourhood \(N\) of the identity there is an
adapted level whose lifted level lies in \(N\). Agreement with the radical lifts holds near the
identity by `LocalSplitData.eventually_lift_eq_of_powerMapOpenAtOne`, the \(n\)-th power maps
of the two radicals being open at the identity. Normality is proved as follows. Choose \(b\)
with \(K(b)\) inside the domain of the splitting and \(a\) with \(K(a)\) inside the set of
\(n\)-th powers of elements of \(K(b)\); the latter set is a neighbourhood of the identity by
`localFieldPowerMapOpenAtOne_generalLinear`. Write \(y\in K(a)\) as \(y=w^n\) with
\(w\in K(b)\), and let \(\gamma\in GL_r(\mathcal O)\) be the image of \(k_0\in K_0\). The
elements \(k_0\,D(w)\,k_0^{-1}\) and \(D(\gamma w\gamma^{-1})\) have the same projection, and
the kernel of the projection is central of exponent \(n\), so their \(n\)-th powers agree
(`pow_eq_of_map_eq_of_central_kernel`). Hence
\(k_0D(y)k_0^{-1}=D(\gamma y\gamma^{-1})\), and \(\gamma y\gamma^{-1}\in K(a)\)
(`conj_mem_rankPrincipalLevel`).

**`exists_kpParabolic_mul`, `exists_kpOppositeParabolic_mul`.** \(\tilde G=\tilde PK_0\) and
\(\tilde G=\tilde P^-K_0\), by lifting the Iwasawa decompositions through the surjective
projection.

**`IsKPRankLevel.projection_mem`, `IsKPRankLevel.oppositeProjection_mem`.** At an adapted
level, the \(\tilde M\)-part of every element of \(\tilde P\cap K\), resp. \(\tilde P^-\cap K\),
lies in \(K\). For \(p=D(y)\in\tilde P\cap K\), factor \(y=l\,m\,u\) as above; since
\(y\in P\) and \(P\cap U^-=1\), \(l=1\). Then \(p=D(m)D(u)\), where \(D(m)\) lies in
\(\tilde M\cap K\) and \(D(u)\) is the canonical lift of \(u\), so the \(\tilde M\)-part of
\(p\) is \(D(m)\in K\). The opposite case is symmetric, with \(u=1\) and the canonical lift of
\(U^-\).

**`relIndex_cosetSubgroup_comap`.** Let \(K(a)\) lie in the domain of the splitting and let
\(K\) be its lifted level. For the preimage \(\tilde Q\) of a subgroup \(Q\le GL_r(F)\), the
relative index of \((\tilde Q\cap K_0)\vee K\) in \(K_0\) is that of
\((Q\cap GL_r(\mathcal O))\vee K(a)\) in \(GL_r(\mathcal O)\). Both \((\tilde Q\cap K_0)\vee K\)
and \(K_0\) contain the kernel of the projection, so `Subgroup.relIndex_map_map` applies. The
images are computed with `Subgroup.map_sup`, `Subgroup.map_comap_eq_self_of_surjective` and
`map_kpRankLevel`. Combined with
`relIndex_parabolic_sup_rankPrincipalLevel` this gives
`relIndex_cosetSubgroup_kpParabolic_eq`.

**`finite_cosets_kpRankLevel`.** For every subgroup \(Q\) of \(\tilde G\) and every level
\(a\), the right cosets of \((Q\cap K_0)\vee K\) in the compact group \(K_0\) are finitely many,
since this subgroup contains the open subgroup \(K\) and is therefore open. No normality is
needed here; at an adapted level the subgroup is the set product \((Q\cap K_0)K\).

## The final argument

Given \(N\), `exists_isKPRankLevel` supplies an adapted level \(a\) with
\(K=\) `kpRankOpenSubgroup σ D a` inside \(N\); \(K\) is compact. The normalized inductions are
the smooth inductions of the inducing representations of the trivial radical characters. By
`levelFixed_inducingRepresentation_eq` and the two projection lemmas, the vectors fixed by
\(\tilde P\cap K\) and by \(\tilde P^-\cap K\) both equal \(\tau^{\tilde M\cap K}\), which is
finite dimensional by admissibility. The coset spaces are finite and equally large, so
`Induction.NormalLevel.finite_fixedVectors_and_finrank_eq` gives the conclusion.
