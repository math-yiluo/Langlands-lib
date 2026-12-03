# Jacquet half moduli and pullback of smooth duals

These identities combine the class-action formula of `normalizedJacquetFunctor`, the
character twist `Jacquet.characterTwistedAction` and transport of smooth vectors under
an isomorphism of topological groups. They give the normalized character cancellation and
dual transport used in the opposite Jacquet component map.

## Normalized Jacquet modules and characters

The section `JacquetLevi` is in namespace `Langlands.Aubert.General`. Its data are a locally
compact nonarchimedean group \(G\), a closed subgroup \(U\) and a subgroup \(M\) normalizing
\(U\). Write \(\delta^{1/2}\) for the closed half modulus `HaarModulus.closedHalfCharacter` of
\(U\) on \(M\).

- `closedHalfCharacter_mul_closedInverseHalfCharacter`: the closed half modulus and the closed
  inverse half modulus `HaarModulus.closedInverseHalfCharacter` multiply to \(1\) at every
  \(m\in M\).
- `normalizedJacquetFunctor_mk_levi`: for a smooth representation \(A\) of \(G\), the class
  of \(A(m)v\) in the normalized Jacquet module `normalizedJacquetFunctor U M` is
  \(\delta^{1/2}(m)\) times the normalized action of \(m\) on the class of \(v\).
- `closedHalfCharacter_eq_of_restrict_eq_inv`: let \(d:H\to\mathbb R_{>0}^\times\) be a
  character of a group \(H\). If the closed restricted modulus
  `HaarModulus.closedRestrictCharacter` at \(m\) equals \(d(h)^{-1}\), then \(\delta^{1/2}(m)\)
  equals `Jacquet.inverseHalfCharacter d h`, that is \(d(h)^{-1/2}\).

## Descent of a covariant linear map

The section `TwistedLift` (same namespace) works with a representation \(\rho\) of a group
\(G\) on \(V\), subgroups \(N\), \(M\) with \(M\) normalizing \(N\), a character
\(\chi:M\to\mathbb C^\times\) and a representation \(\sigma\) of \(M\) on \(W\).

- `inv_character_smul_of_eq_smul`: if \(x=\chi(m)\,y\), then \(\chi^{-1}(m)\,x=y\).
- `twistedLiftIntertwining`: let \(L:V\to W\) be linear with \(L\circ\rho(n)=L\) for
  \(n\in N\) and \(\chi(m)\,L(\rho(m)v)=\sigma(m)L(v)\) for \(m\in M\). Then \(L\) descends
  (`Jacquet.lift`) to an intertwiner from `Jacquet.characterTwistedAction ρ N M hMN χ` to
  \(\sigma\). That action is the action of \(M\) on the \(N\)-coinvariants of \(V\) by
  \(\chi(m)\rho(m)\).
- `twistedLiftIntertwining_mk`: the descended intertwiner sends the class of \(v\) to
  \(L(v)\), by definition. `twistedLiftIntertwining_ne_zero`: it is nonzero as soon as
  \(L(v)\ne0\) for some \(v\).
- `exists_mem_mul_of_exists`: a factorization \(g=qk\) with \(q\), \(k\) elements of the
  subgroups \(P\), \(K\) gives one with \(q\in P\), \(k\in K\). It converts an Iwasawa
  hypothesis stated with subtypes into the form `CompactInduction.integralDualEquiv` takes.

## Smooth duals along an isomorphism of groups

The section `DualPullback` (same namespace) takes a representation \(\rho\) of a topological
group \(G\) and an isomorphism of topological groups \(e:H\cong G\).

- `smoothDualPullbackLinearEquiv ρ e`: the smooth dual of \(\rho\) is the smooth dual of the
  pullback \(\rho\circ e\), with the same underlying functionals
  (`isSmoothVector_dual_comp_continuousMulEquiv_iff`). `smoothDualPullbackLinearEquiv_val`
  records that the underlying functional is unchanged.
- `smoothDualPullbackLinearEquiv_map`: the identification carries the smooth contragredient of
  \(\rho\) at \(e(h)\) to the smooth contragredient of \(\rho\circ e\) at \(h\).
