# Root characters of Weyl twists

The module `Langlands.Covering.KazhdanPatterson.KPRootPowerCharacterWeylTwist`
works in the setting below, which includes the diagonal formula `hσ` and the
coefficient exponent `hA` wherever root characters occur. It collects identities for Weyl twists of characters of the centre of the
covered diagonal torus and for root diagonal tuples. It also introduces the
non-resonance condition that the irreducibility criterion of Kazhdan and
Patterson imposes on all roots, and shows that every Weyl twist preserves it.
The transformation of root characters under Weyl twists,
`kpRootPowerCharacter_weylTwist`, and the inversion formula
`kpRootPowerCharacter_swap` are taken from
`Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl`.

## Setting

\(\sigma\) is a central cocycle of \(\mathrm{GL}_r(F)\) with values in a
commutative group \(A\) killed by \(n\), whose restriction to the diagonal
torus is the torus pairing `torusPairing H c` (hypothesis `hσ`). For a
character \(\omega\) of the centre \(Z(\widetilde T)\) of the covered diagonal
torus and positions \(i,j\), the root character
`kpRootPowerCharacter σ H c n hA hσ ω i j` is
\[
  \omega_{ij}(x)=\omega\bigl(s(\alpha_{ij}^\vee(x)^n)\bigr),
\]
where \(\alpha_{ij}^\vee(x)\) = `kpRootDiagonal i j x` is the diagonal tuple
with \(x\) at \(i\), \(x^{-1}\) at \(j\) and \(1\) elsewhere, and \(s\) is the
section of the cover. For a lift \(g\) of the permutation matrix of \(w\),
`kpWeylTwist σ hg ω` is \(h\mapsto\omega(g^{-1}hg)\).

## Results

- `kpWeylTwist_kpWeylTwist`: twisting first by \(g_2\) and then by \(g_1\) is
  twisting by \(g_1g_2\).
- `inv_mul_sectionMap_diagonal_pow_mul`: for a lift \(g\) of the permutation
  matrix of \(w\) and a tuple \(t\) whose torus pairing with itself is
  unchanged by \(w\), conjugation by \(g\) sends \(s(\operatorname{diag}(t)^n)\)
  to \(s(\operatorname{diag}(t\circ w)^n)\).
- `kpRootDiagonal_comp_perm`, `kpRootDiagonal_swap`: composing
  \(\alpha_{ij}^\vee(x)\) with \(w\) gives \(\alpha_{w^{-1}i,\,w^{-1}j}^\vee(x)\),
  and \(\alpha_{ji}^\vee=(\alpha_{ij}^\vee)^{-1}\).
- `torusPairing_kpRootDiagonal`: for \(i\ne j\) the torus pairing of
  \(\alpha_{ij}^\vee(x)\) with \(\alpha_{ij}^\vee(y)\) is \(H(x,y)^{-1}\), for
  either order of \(i,j\). The determinant of \(\alpha_{ij}^\vee(x)\) is \(1\),
  so the parameter-\(c\) factor is trivial, and the only pair of positions
  contributing to the product is \(\{i,j\}\): it contributes \(H(x,y^{-1})\)
  when \(i<j\) and \(H(x^{-1},y)\) when \(j<i\).
  `torusPairing_kpRootDiagonal_self` is the case \(y=x\).
- `IsKPRootNonresonant`: every \(\omega_{ij}\) with \(i\ne j\) differs from
  the residue-normalized absolute value `kpAbsoluteValueCharacter F` and from
  its inverse. `isKPRootNonresonant_iff` shows that it suffices to check
  \(i<j\), which is the root condition of Kazhdan–Patterson Corollary I.2.8.
  The proof uses \(\omega_{ji}=\omega_{ij}^{-1}\) (`kpRootPowerCharacter_swap`).
  `IsKPRootNonresonant.kpWeylTwist` shows that the condition is preserved by
  every Weyl twist, since the root characters of the twist are
  \(({}^{w}\omega)_{ij}=\omega_{w^{-1}i,\,w^{-1}j}\)
  (`kpRootPowerCharacter_weylTwist`).

## Proof of the conjugation formula

Let \(y\) lie over \(\operatorname{diag}(t)\). Induction on \(k\) with the
diagonal cocycle formula gives
\[
  y^k=\Bigl(y_{\mathrm{coef}}^{\,k}\prod_{l<k}\tau(t,t)^l\Bigr)\cdot s(\operatorname{diag}(t)^k)
\]
for the torus pairing \(\tau\). For \(k=n\) the coefficient \(y_{\mathrm{coef}}^{\,n}\)
is \(1\), since \(A\) is killed by \(n\). So
\(y^n=\iota(\kappa(t))\,s(\operatorname{diag}(t^n))\) with
\(\kappa(t)=\prod_{l<n}\tau(t,t)^l\), which depends only on \(\tau(t,t)\).
Apply this to \(y=s(\operatorname{diag}(t))\) and to its conjugate
\(g^{-1}yg\), which lies over \(\operatorname{diag}(t\circ w)\). Conjugation
commutes with powers and fixes the central coefficient \(\iota(\kappa(t))\).
When \(\tau(t\circ w,t\circ w)=\tau(t,t)\) the two coefficients agree and
cancel, which gives `inv_mul_sectionMap_diagonal_pow_mul`. For
\(t=\alpha_{ij}^\vee(x)\) both pairings equal \(H(x,x)^{-1}\) by
`torusPairing_kpRootDiagonal_self`. No antisymmetry of \(H\) is used.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770):
the twist \({}^{w}\omega(h)=\omega(h^{w})\) on p. 59 (PDF p. 26), the root
characters \(\omega_\alpha^n\) on p. 62 (PDF p. 29), and the root condition
of Corollary I.2.8 on p. 71 (PDF p. 38). The conjugation formula and its
proof above are worked out for the Lean definitions.
