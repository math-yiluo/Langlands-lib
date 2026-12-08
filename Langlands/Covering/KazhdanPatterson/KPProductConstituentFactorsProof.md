# Irreducible subrepresentations and quotients of regrouped products

This module proves `KPProductConstituentFactorsStatement` (module
`KPProductConstituentFactorsStatement`) as the theorem `kpProductConstituentFactors`. The
statement combines Proposition 5.2(1) (exactness of the product in each factor) with relation
(5.3) of Proposition 5.2(4) of Kaplan, Lapid and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a non-archimedean local
field* (Represent. Theory 27, 2023).

## The statement

Let \(F\) be a non-archimedean local field and \(n\) a natural number with \(n\ne0\) in \(F\) and
a primitive \(n\)-th root of unity in \(F\). Let \(H\) be the norm residue pairing or its inverse,
and let \(G_s\) be the Kazhdan–Patterson cover of \(\mathrm{GL}_s(F)\) with parameter \(c\): the
cocycle `steinbergKPCocycle` with twist \(0\), multiplied by `determinantTwist H c`. Fix a
faithful character \(\varepsilon\) of \(\mu_n(F)\); genuine means that \(\mu_n(F)\) acts through
\(\varepsilon\). Let \(C\) be a nonempty block shape of \(r\) and \(S\) a refinement of each block
\(C_i\) into a nonempty block shape \(S_i\), with flattened shape \(C\flat S\) = `C.flatten S`.
Let \(\varphi_{i,l}\) be irreducible genuine representations of the covers of the refined
blocks, and let

- \(\tau_{S,i}\) be a metaplectic tensor product of \((\varphi_{i,l})_l\) on the covered Levi of
  \(S_i\), for comparison data `mS i` and a character \(\omega_{S,i}\) of the centre of
  \(G_{C_i}\), with normalized induction \(I_{S,i}\) to \(G_{C_i}\);
- \(\tau_B\) be a metaplectic tensor product of the concatenated family
  \((\varphi_{i,l})_{(i,l)}\) on the covered Levi of \(C\flat S\), for comparison data `mB` and a
  character \(\omega\) of the centre of \(G_r\), with normalized induction \(I_B\) to \(G_r\);
- `mC` be comparison data for the block Levi cocycle of \(C\), and \(Z\) an irreducible genuine
  representation of \(G_r\).

If \(Z\) is a subrepresentation of \(I_B\) (there is an injective intertwiner), then there are
irreducible genuine actual subquotients \(X_i\) of the \(I_{S,i}\) and a metaplectic tensor product
\(\tau_C\) of \((X_i)_i\) on the covered Levi of \(C\), for `mC` and \(\omega\), such that \(Z\) is a
subrepresentation of the normalized induction of \(\tau_C\). If \(Z\) is a quotient of \(I_B\)
(there is a surjective intertwiner), the same holds with \(Z\) a quotient of the normalized
induction of \(\tau_C\).

## Route

Kaplan, Lapid and Zou obtain such statements from the exactness of the product in each factor
and the associativity (5.3). The Lean proof works on the covered Levi \(M\) of \(C\) with the
relative normalized induction \(R\) of \(\tau_B\) from the covered Levi of \(C\flat S\) to \(M\)
(`refinedCoveredInductionFunctor`). By induction in stages, \(I_B\) is the normalized induction
of \(R\).

## The proof

`kpProductConstituentFactors : KPProductConstituentFactorsStatement` takes the data of the
statement.

1. *Hypotheses on \(H\) and the covers, as in `kpProductAssociativity`.* \(H\) is
   skew-symmetric (`hilbertParameter_skew`) with radical the \(n\)-th powers
   (`hilbertParameter_radical`); the torus law is `steinbergKPCocycle_diagonal` transported
   along `steinbergKPCocycle_eq_twist_zero`; and \(r>0\).
2. *Comparison data with cochain one.* `kpSteinbergBlockMapData` gives comparison data `m`,
   `m₀`, `mᵢ` for \(C\), \(C\flat S\) and the \(S_i\) with trivial cochains. By
   `isGenuineMetaplecticTensorProduct_iff_of_comparison`, \(\tau_B\) and the \(\tau_{S,i}\) are
   metaplectic tensor products for these data; for \(\tau_{S,i}\) the family is
   `nestedRankRep C S K H c ε D α i`, which equals \((\varphi_{i,l})_l\) (`nestedRankRep_heq`).
3. *Compatibility.* `refinedPowerCentralCompatible_of_flatten` gives
   `RefinedPowerCentralCompatible C S K H c m hC ε D τS ω`.
4. *From an irreducible subquotient of \(R\) to a factorization.* Let \(Y\) be an irreducible
   genuine representation of \(M\) that is an actual subquotient of \(R\).
   - The centre of \(G_r\) acts on \(\tau_B\) through \(\omega\), hence on \(R\)
     (`refinedCoveredInduction_apply_center`) and on its subquotient \(Y\)
     (`WeylBranchPieces.IsSubquotient.apply_eq_smul`).
   - \(Y\) is admissible (`leviPreimage_isAdmissible_of_isIrreducible`), so it is a metaplectic
     tensor product, for `m`, of irreducible genuine block representations \(\pi_i\) for some
     character (`exists_isGenuineMetaplecticTensorProduct_of_isAdmissible`). The character
     enters the predicate only through the central action, so by the previous point \(Y\) is a
     metaplectic tensor product of the \(\pi_i\) for \(\omega\).
   - `exists_blockSubquotients_of_isSubquotient_refinedInduction` replaces the \(\pi_i\) by
     irreducible genuine actual subquotients \(X_i\) of the \(I_{S,i}\), keeping \(Y\) and
     \(\omega\).
   - `isGenuineMetaplecticTensorProduct_iff_of_comparison` changes `m` to `mC`. So \(X\) and
     \(\tau_C=Y\) form a factorization in the sense of the statement.
5. *Subrepresentations.* If \(Z\) embeds in \(I_B\),
   `exists_irreducible_subquotient_refinedCoveredInduction_of_isSubrepresentation` (with the
   irreducibility and central character of \(\tau_B\)) gives an irreducible genuine actual
   subquotient \(Y\) of \(R\) with \(Z\) embedded in the normalized induction of \(Y\); step 4
   completes the proof.
6. *Quotients.* If \(Z\) is a quotient of \(I_B\),
   `exists_irreducible_subquotient_refinedCoveredInduction_of_isQuotient` gives \(Y\) with \(Z\)
   a quotient of the normalized induction of \(Y\), and step 4 applies again.
