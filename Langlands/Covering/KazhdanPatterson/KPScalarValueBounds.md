# Spherical bounds for scalar values of genuine principal series

Let \(F\) be a nonarchimedean local field, \(n\) a natural number nonzero
in \(F\), \(\widetilde G\) the extension of \(\mathrm{GL}_{m+1}(F)\) by
a central cocycle \(\sigma\) with values in \(\mu_n(F)\), with
projection \(q\), and \(P\) a `KPPrincipalSeriesCharacter`: a maximal
commutative subgroup \(\Omega\) of the covered diagonal torus
\(\widetilde T\) with a genuine character \(\omega\). For a vector \(f\)
of the principal series of \(P\), \(S_f\) is its scalar value function
`P.scalarValue hn f` on \(\widetilde G\) (module
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral`).

Fix \(\pi\in F^\times\) of order one. The module
`Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter` attaches
to \(P\) its absolute character \(A_P\) on \(\widetilde T\) and the
exponent character \(\chi_P(\lambda)=A_P(\widetilde{\pi^\lambda})\);
\(\Psi_{\chi_P}\) is the positive spherical function `spherical hπ χ_P`
of the module `Langlands.Group.GL.IwasawaSphericalFunction`, with
\(\Psi_\chi(u\,\pi^\lambda k)=\chi(\lambda)\) for \(u\) upper unipotent
and \(k\in\mathrm{GL}_{m+1}(\mathcal O_F)\). This module compares
\(|S_f|\) with \(\Psi_{\chi_P}\circ q\) from both sides:

- a **majorant**: \(|S_f|\le M\,\Psi_{\chi_P}\circ q\) for every \(f\);
- a **minorant**: if \(S_f(y)\ne0\), then
  \(\Psi_{\chi_P}\circ q\le M\sum_{c\in s}|S_f(\,\cdot\,c)|\) for a
  finite set \(s\);
- the principal series has a vector with a nonzero scalar value.

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
proof of Proposition I.2.3, pp. 62–64, PDF pp. 29–31) reduce the
convergence of the intertwining integrals of genuine principal series
to integrals of functions of the torus component of the Iwasawa
decomposition. The two bounds make that reduction precise for every
vector: the majorant gives convergence from the positive integral of
\(\Psi_{\chi_P}\), and the minorant gives finiteness of that positive
integral from absolute convergence of the scalar integrals. The
statements and proofs are internal to the Library.

## Iwasawa decomposition on the cover

`exists_kpIwasawa`: every \(z\in\widetilde G\) is
\(z=u\,\widetilde{\pi^\lambda}\,k\) with \(u\) in the lifted upper
unipotent group `kpWhittakerSubgroup`, \(\widetilde{\pi^\lambda}\) the
chosen lift `torusLift σ π λ` of the diagonal matrix
\(\pi^\lambda\), \(\lambda\) the Iwasawa exponent
`iwasawaExponent hπ (q z)`, and \(q(k)\in\mathrm{GL}_{m+1}(\mathcal
O_F)\). It lifts the Library's `GeneralLinear.Iwasawa.exists_eq_exponent`
(module `Langlands.Representation.Whittaker.Iwasawa`) through the
canonical lift of the upper unipotent group.

## Cosets of the inducing subgroup

`cosetRep j` is a representative of the right coset \(j\) of \(\Omega\)
in \(\widetilde T\), and `exists_mul_cosetRep` writes every
\(t\in\widetilde T\) as \(a\cdot\)`cosetRep j` with \(a\in\Omega\). The
quotient is finite (`finite_quotient`, from the Library's
`finiteIndex_of_isMaximalCommutative`, module
`Langlands.Covering.KazhdanPatterson.KPTorusInductionRank`).

`cosetCompact` is the union over the cosets \(j\) of the translates
`cosetRep j`\(\,\cdot\,q^{-1}(\mathrm{GL}_{m+1}(\mathcal O_F))\). It is
nonempty and compact (`isCompact_cosetCompact`): the preimage of the
compact group \(\mathrm{GL}_{m+1}(\mathcal O_F)\) is compact because
\(q\) is open, continuous and surjective with finite kernel (the
Library's `isCompact_preimage_of_finite_ker`, module
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry`), and
the union is finite.

`exists_decomposition`: every \(z\) is
\[
z=u\,a\,(\rho_j k),\qquad u\in\widetilde U,\ a\in\Omega,\
\rho_j=\text{`cosetRep j`},\ q(k)\in\mathrm{GL}_{m+1}(\mathcal O_F),
\]
with \(A_P(a)\,A_P(\rho_j)=\chi_P(\lambda)\) for the Iwasawa exponent
\(\lambda\) of \(q(z)\). This combines the Iwasawa decomposition with
the coset decomposition of \(\widetilde{\pi^\lambda}\) and
`absCharacter_eq_exponentCharacter`.

## The majorant

`exists_enorm_scalarValue_le`: for every \(f\) there is \(M\ge0\) with
\[
|S_f(z)|\le M\,\Psi_{\chi_P}(q(z))\qquad(z\in\widetilde G).
\]
Proof: \(S_f\) is continuous (`continuous_scalarValue`), so \(|S_f|\) is
bounded by some \(B\) on the compact set `cosetCompact`. For
\(z=u\,a\,(\rho_jk)\), `nnnorm_scalarValue_mul` gives
\(|S_f(z)|=A_P(a)\,|S_f(\rho_jk)|\le
\chi_P(\lambda)\,A_P(\rho_j)^{-1}B\), and \(M=B\sum_jA_P(\rho_j)^{-1}\)
works.

## The minorant

`exists_spherical_le_sum`: if \(S_f(y)\ne0\), there are a finite set
\(s\subset\widetilde G\) and \(M\ge0\) with
\[
\Psi_{\chi_P}(q(z))\le M\sum_{c\in s}|S_f(zc)|\qquad(z\in\widetilde G).
\]
Proof: each \(c\) in `cosetCompact` has the open neighbourhood
\(\{x : S_f(x\,c^{-1}y)\ne0\}\). Finitely many of them, for
\(c\in t\), cover the compact set. The continuous function
\(\Phi(x)=\sum_{c\in t}|S_f(x\,c^{-1}y)|\) is then positive on
`cosetCompact` and attains a minimum \(\delta>0\) there. For
\(z=u\,a\,(\rho_jk)\), `nnnorm_scalarValue_mul` gives
\(\Phi(z)=A_P(a)\,\Phi(\rho_jk)\ge A_P(a)\,\delta\), so
\(\chi_P(\lambda)=A_P(a)A_P(\rho_j)\le(R/\delta)\,\Phi(z)\) with
\(R=\sum_jA_P(\rho_j)\). The set is \(s=\{c^{-1}y : c\in t\}\).

## A vector with a nonzero scalar value

`exists_scalarValue_ne_zero`: some \(f\) and \(y\) have
\(S_f(y)\ne0\). Otherwise every \(S_f\) vanishes, so the principal
series is zero (`scalarValue_injective`), and so is its space of
Whittaker functionals for a unitary additive character \(\psi\) (which
exists by the Library's `HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`).
But the Library's `kpWhittakerDimension` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionProof`) gives
that space the dimension \([\widetilde T:\Omega]\), which is finite and
nonzero.
