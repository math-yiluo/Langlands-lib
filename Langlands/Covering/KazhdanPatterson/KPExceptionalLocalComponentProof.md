# Local components of exceptional quasicharacters are exceptional: proof

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof` proves
`KPExceptionalLocalComponentStatement` as the theorem `kpExceptionalLocalComponent`.

## Statement

Let \(K\) be a number field containing a primitive \(n\)-th root of unity, and let
\(D\) = `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` be the adelic
cocycle data of the Kazhdan–Patterson cover of \(\mathrm{GL}_r(\mathbb A_K)\) built from the
Hilbert symbol. Let \(\omega\) be a homomorphism `kpPowerCenterPreimage D c →* ℂˣ` satisfying
`IsKPAdelicExceptionalCharacter D c ω`. Let \(v\) be a finite place, \(\sigma_v\) =
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` the local cover at \(v\),
\(j_v\) = `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs` its inclusion
into the adelic cover, and \(\chi\) a character of the centre of the covered torus of
\(\sigma_v\) with \(\chi(z)=\omega(j_v z)\) whenever \(j_v z\) lies in
`kpPowerCenterPreimage D c`. Then, for every proof `hσv` that \(\sigma_v\) is given on the
diagonal torus by the torus pairing of \(H\) = `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v`,
the character \(\chi\) is exceptional (`IsKPExceptionalCharacter`): for \(j=i+1\) and every
\(a\in K_v^\times\),
\[
  \chi\bigl(s(\alpha^\vee_{ij}(a)^n)\bigr) = |a|_v ,
\]
where \(s\) is the section of \(\sigma_v\), \(\alpha^\vee_{ij}(a)\) = `kpRootDiagonal i j a` is the
diagonal matrix with \(a\) at \(i\) and \(a^{-1}\) at \(j\), and \(|\cdot|_v\) is the normalized
absolute value `kpAbsoluteValueCharacter`. This is the passage from the global exceptional
condition of Kazhdan and Patterson (*Metaplectic forms*, §II.1) to the local one (§I.2).

## Proof

Write \(t=\alpha^\vee_{ij}(a)\), \(g=s(t)\) and \(b=s(\operatorname{diag}(e_i(-1)))\), where
\(e_i(-1)\) is `Pi.mulSingle i (-1)`.

1. **Local corrected power.** For any central cocycle on \(\mathrm{GL}_r(F)\) that is given on
   the diagonal torus by `torusPairing H c`, `sectionMap_diagonalUnits_pow` proves
   \(s(u)^k = T(u,u)^{\binom k2}\,s(u^k)\) by induction on \(k\), with \(T\) the torus pairing,
   and `commutatorElement_sectionMap_diagonalUnits` proves that \([s(u),s(u')]\) is the
   coefficient `torusCommutatorPairing H c u u'`. If \(H\) is skew-symmetric and satisfies
   \(H(x,-x)=1\), then `torusPairing_kpRootDiagonal_self` gives \(T(t,t)=H(a,a)^{-1}\),
   `torusCommutatorPairing_mulSingle` gives the commutator coefficient \(H(a,-1)^{-1}\), and
   their product is \(H(a,-a)^{-1}=1\). Since the coefficients are central,
   `sectionMap_kpRootDiagonal_pow_mul_commutator` follows:
   \[ g^k\,[g,b]^{\binom k2} = s(t^k). \]
2. **The local pairing.** `kpFinitePlaceHilbertPairing_swap` and
   `kpFinitePlaceHilbertPairing_neg_self` prove that \(H\) is skew-symmetric and that
   \(H(x,-x)=1\): by `WeilHilbertSymbol.kpNumberFieldPlacePairing_finite` and
   `WeilHilbertSymbol.kpNumberFieldPlacePairing_apply`, \(H\) is the image of the Steinberg
   symbol `placeSteinbergSymbol hζ (.inl v)` with its arguments exchanged, and the laws
   `SteinbergSymbol.swap` and `SteinbergSymbol.neg_self` apply.
3. **Components of adelic elements.** `kpFinitePlaceAdelicEmbedding_right` computes the
   component of \(j_v x\) as the restricted-product element supported at \(v\) with value the
   component of \(x\) (`kpFinitePlaceAdelicEmbedding_right_self`,
   `kpFinitePlaceAdelicEmbedding_right_of_ne`), using
   `WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right`. Consequently
   `kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding_diagonalUnits` shows that the
   image of \(j_v(s(\operatorname{diag} u))\) in \(\mathrm{GL}_r(\mathbb A_K)\) is the diagonal
   matrix of the ideles `kpPlaceIdeleInclusion (.inl v) (u k)` (through
   `kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits`, which holds for any
   restricted-product cocycle data over these levels).
   `right_apply_of_kpNumberFieldAdelicProjection_eq_kpSignMatrix` shows that every element of
   the adelic cover over `kpSignMatrix K i` has component \(\operatorname{diag}(e_i(-1))\) at
   every place, by evaluating the matrix entries at the place.
4. **The adelic image of the local root power.** `kpFinitePlaceAdelicEmbedding_kpRootDiagonal_pow`
   proves
   \[ j_v\bigl(s(t^n)\bigr) = \texttt{kpRootPowerLift}\ D\ (\texttt{kpSignMatrix}\ K\ i)\
      (\texttt{kpCorootMatrix}\ i\ j\ x),\qquad x = \texttt{kpPlaceIdeleInclusion}\ (.\mathrm{inl}\ v)\ a. \]
   By step 3, \(m=j_v(g)\) lies over \(\alpha^\vee_{ij}(x)\) (using \(\alpha^\vee_{ij}(a)\) =
   `kpCorootTuple i j a` and `kpCorootTuple_map`). Choose \(m'\) over `kpSignMatrix K i`; then
   `kpRootPowerLift_eq` gives `kpRootPowerLift` \(= m^n[m,m']^{n(n-1)/2}\). Write
   \(m'=j_v(b)\,m''\). The component of \(m''\) at \(v\) is trivial by step 3, and the components
   of \(m\) away from \(v\) are trivial, so \(m\) and \(m''\) commute
   (`RestrictedProductCocycleData.commute_of_disjoint_support`: the cocycle of the adelic
   extension is the finite product of the local cocycles, each trivial when one argument is
   \(1\)). Hence \([m,m'] = [m,j_v(b)] = j_v[g,b]\)
   (the private lemma `commutatorElement_mul_right_eq_of_commute`), and step 1 with \(k=n\), together with
   \(\binom n2 = n(n-1)/2\) (`Nat.choose_two_right`) and step 2, gives the claim.
5. **Conclusion.** The element \(z\) = `kpTorusPowerSection … t` of the centre has underlying
   element \(s(t^n)\) (`kpTorusPowerSection_apply_coe`). By step 4 and `kpRootPowerLift_mem`,
   \(j_v z\) lies in `kpPowerCenterPreimage D c` and equals `kpRootPowerElement D c hA i j x`,
   so the compatibility hypothesis gives \(\chi(z)=\omega(\texttt{kpRootPowerElement}\ D\ c\
   hA\ i\ j\ x)\), and `IsKPAdelicExceptionalCharacter.rootPowerElement_simple` turns this into
   the idele norm `IdeleAbsoluteValue.full K x`. By `kpPlaceIdeleInclusion_inl` and
   `IdeleAbsoluteValue.coe_full_finiteIdeleInclusion` this norm is \(\lVert e(a)\rVert\) for the
   completion isomorphism \(e\) = `finitePlaceCompletionRingEquiv v`. On the other side,
   `kpAbsoluteValueCharacter_finiteCompletion` identifies the normalized absolute value with
   the \(v\)-component of the Hecke character `HeckeCharacter.normPower K 1`, whose value at
   \(a\) is \(\exp(\log\lVert e(a)\rVert)=\lVert e(a)\rVert\)
   (`HeckeCharacter.normPower_finiteComponent`, `Real.exp_log`).

The hypothesis of the statement on the kernel homomorphisms \(\rho\) (that they send the torus
defects to the inverse place pairings) is not used by the proof.
