# Continued Borel expansion for compact-finite sections

`kpContinuedConstantTermKFinite` proves `KPContinuedConstantTermKFiniteStatement`.
Fix the Hilbert-symbol cover of Kazhdan and Patterson with its rational lift, a genuine
inducing character with real exponent \(l\), and a continuation `Eis` with domain \(U\).
The chamber agreement and pointwise meromorphy hypotheses on `Eis` are required for
sections finite under the preimage of the standard archimedean compact subgroup.
For each such section \(f\), the proof constructs meromorphic coefficients \(M_w\) with
one open dense holomorphy domain \(D_M\). For \(\nu\in U\cap D_M\), the Borel constant
term at \(g\) equals

\[
  \sum_w \|t\|^{w\nu} M_w(\nu,g), \qquad (w\nu)_i=\nu_{w^{-1}i},
\]

where \(t\) is the Iwasawa diagonal chosen by `flatBorelFamily` for the image of \(g\).
The constant term itself is meromorphic with the full supplied holomorphy domain \(U\).

## Proof

The formula in the chamber of absolute convergence is Kazhdan and Patterson,
*Metaplectic forms*, Proposition II.1.2 (p. 110). We follow the gluing and identity
theorem argument of `KPContinuedConstantTermReduction` with the compact-finite
continuation inputs and the same restricted section space throughout.

1. Take `adeleCovolumeHaar K`, of additive covolume one. For each permutation \(w\), use
   `kpEisensteinWeylCharacter` for the conjugate character. Apply the intertwining clause
   of `kpCoverEisensteinInstance_of_cover coverEisensteinTheorem`, the finite central
   covering version of Bernstein and Lapid, *On the meromorphic continuation of
   Eisenstein series*, Theorem 2.3 (3). It gives a continuation
   \(M'_w(\nu,g)=\sum_i c_i(\nu)\psi_i(g)\) with finitely many compact-finite sections.
   For a nonempty expansion the meromorphy of the first coefficient ensures the common
   domain \(U_w\) is open and dense. Each scalar evaluation is meromorphic there by
   multiplication by constants and finite summation. For an empty expansion the sum
   vanishes and we take \(U_w=\mathbb C^r\).
2. In `expansion_of_intertwiningContinuation`, glue \(M'_w\) to the normalized
   intertwining integral of the flat family through \(f\) on the convergence chamber
   \(C\). The gluing theorem `isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining`
   gives meromorphy with domain \(U_w\cup C\). Restrict to the finite intersection
   \(D_M=\bigcap_w(U_w\cup C)\), still open and dense. On \(C\), every flat family
   through \(f\) equals the chosen one. The normalization identity gives the required
   intertwining integral for every Iwasawa diagonal. This use of `flatBorelFamily`
   only multiplies an evaluated coefficient by the height character. No coefficient
   is passed back to `Eis` as a section.
3. `kpContinuedConstantTermMeromorphyKFinite` supplies the constant term's meromorphy
   with domain \(U\). For fixed \(g\), the height characters are entire in the permuted
   parameter, so the Weyl sum is meromorphic with domain \(D_M\).
4. On \(C\) the chamber agreement for \(f\) and
   `kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily` give the expansion. Since
   \(C\) is open and nonempty, `IsMeromorphicOn.eq_of_eqOn_isOpen` extends the identity
   to all of \(U\cap D_M\).
