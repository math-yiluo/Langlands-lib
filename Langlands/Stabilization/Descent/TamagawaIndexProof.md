# Proof of the Tamagawa index identity

`Langlands.Stabilization.Descent.tamagawaIndex` proves
`TamagawaIndexStatement`, the index calculations of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.14,
pp. 910–915, with the constant \(C(\widetilde G)\) of VII.5.8, p. 830.
It combines four theorems imported from the modules
`TamagawaComponentsProof`, `TamagawaDualityProof`,
`TamagawaRestrictionProof` and `TamagawaLatticeProof`:
`tamagawaComponents`, `tamagawaDuality`, `tamagawaRestriction` and
`tamagawaLattice`, the proofs of `TamagawaComponentsStatement`,
`TamagawaDualityStatement`, `TamagawaRestrictionStatement` and
`TamagawaLatticeStatement`. Two private lemmas of the module,
`index_additive` and `combine_indices`, do the remaining bookkeeping.

The notation is that of the statement's page: \(n\) is the order of
`Components ρ`, \(I_0\) the index of the image of `fullRestriction R`,
\(J\) the index of the image of `thetaRestriction R θ`, \(\delta\) is
`splitDet θ`, \(k\) the component order of \(Z\),
\(x=|\ker r|/[B:r(\mathrm{stableX}\,R)]\), \(v_G,v_H\) the covolumes
of `LG`, `LH` for `μ`, and \(C\) is `descentConstant` applied to
\(\delta,\tau,v_G,n,k\).

## The component count \(dI_0=n\)

1. `tamagawaComponents`, applied to the complex `coverCharacters R`,
   the logarithm diagram `L`, the representation `ρ` and the map `p`
   with the invariant lifting and period hypotheses of the statement,
   gives an isomorphism \(e\) from \(H^0\) of `coverCharacters R` onto
   `Components ρ`. Since `Components ρ` is finite, so is this
   \(H^0\); this is the finiteness instance that `tamagawaDuality`
   requires.
2. The second conclusion of `tamagawaDuality`, applied to the pairings
   `a`, `b` with the vanishing, discreteness, injectivity and adjunction
   hypotheses, is that \(d\) equals the index of the image of the map
   induced on \(H^0\) by `dualRestriction R`.
3. `tamagawaRestriction` applies to `dualRestriction R`: both complexes
   have trivial first term, the action on `torusCharacters R` is
   discrete, the map `g` of `torusCharacters R` is the pullback
   `xPull R.v`, assumed injective, and the middle component of
   `dualRestriction R` is the identity, hence bijective. Its last
   conclusion says that the index of step 2 times the index of the
   image of `restrictFixed (dualRestriction R)` is the order of
   \(H^0\) of `coverCharacters R`.
4. `fullRestriction R` is `restrictFixed (dualRestriction R)` written
   additively, and `index_additive` states that `MonoidHom.toAdditive`
   preserves the index of the range. Rewriting with steps 2 and 3 and
   replacing the order of \(H^0\) by \(n\) through \(e\) gives
   \(dI_0=n\), the first conclusion.

## Equation (7)

`tamagawaLattice`, applied to \(f=\) `thetaRestriction R θ` from
`thetaFixed θ` to `stableX R`, the map \(r\), the two bases, the
lattices `LG`, `LH` with the identifications `j`, `l`, the injectivity
of the composite and the compatibility of the dual composite with the
inclusion, has as its second conclusion \(xv_H=Jv_G\). This is the
first part of the second conclusion.

## The formula for \(d\)

The image of `thetaRestriction R θ` lies in the image of
`fullRestriction R`, since the first map is the restriction of the
second to `thetaFixed θ`. For this inclusion
`AddSubgroup.relIndex_mul_index` gives the relative index times
\(I_0\) as \(J\); with the assumed relative index \(\delta/k\) this
reads \((\delta/k)I_0=J\) in the reals. Moreover \(x\neq0\), since
the finite kernel of \(r\) has positive order and its range has finite,
hence nonzero, index, and \(v_H>0\) by `ZLattice.covolume_pos`.

The lemma `combine_indices` takes natural numbers \(d,i,j,n,k\) and
reals \(\delta,\tau,v,w,x\) with \(di=n\), \((\delta/k)i=j\),
\(xw=jv\) and \(x,w,\tau\neq0\), and concludes
\(d=x^{-1}\tau C^{-1}w^{-1}\) for
\(C=\delta^{-1}\tau v^{-1}n^{-1}k\), the definition of
`descentConstant`. Its proof multiplies \(d\) by
\((xw)(xw)^{-1}\) and \(\tau\tau^{-1}\), replaces \(xw\) by
\((\delta/k)iv\) and \(n\) by \(di\), and closes the resulting identity
of field expressions with `ring`. Only \(x\), \(w\) and \(\tau\) need
to be nonzero, to insert the two factors equal to one; the
rearrangement itself holds with the convention \(0^{-1}=0\) and needs
no nonvanishing of \(\delta\), \(k\), \(i\) or \(v\).

Applied with \(d\), \(i=I_0\), \(j=J\), \(v=v_G\), \(w=v_H\) and the
three identities above, `combine_indices` gives
\(d=x^{-1}\tau C^{-1}v_H^{-1}\), the second part of the second
conclusion.
