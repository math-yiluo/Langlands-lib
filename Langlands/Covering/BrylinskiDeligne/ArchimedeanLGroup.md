# Weissman's L-group of a Brylinski–Deligne cover over \(\mathbb R\) and over \(\mathbb C\)

This module specializes the abstract group extension of a lattice datum
(`LGroup`, `lGroupExtension` and `lGroupKerSplitting` in
`Langlands.Covering.BrylinskiDeligne.FundamentalExtension`) to the two archimedean local
fields using the formulas of Gan–Gao §5.2. The pairing is the \(n\)-th Hilbert symbol
followed by a homomorphism to \(\mathbb C^\times\). The characters of the lattice quotient
map into the centre of the complex dual group by `dualCentreCharacter`
(`Langlands.Covering.BrylinskiDeligne.DualGroup`). The maps to \(F^\times/F^{\times n}\)
use the reciprocity coordinates of the concrete groups `RealWeil` and `ComplexWeil`
(`Langlands.Weil.Archimedean`).

## Degrees

Gan–Gao §3.1 form the \(n\)-th Hilbert symbol of a local field \(F\) for \(n\) dividing the
number \(\#\mu(F)\) of roots of unity in \(F\).

- Over \(\mathbb R\), \(\mu(\mathbb R)=\{\pm1\}\), so \(n=1\) or \(n=2\). The definitions take
  a proof `hn : n = 1 ∨ n = 2`, as the Library's real Hilbert symbol `realHilbertSymbol n hn`
  does (`Langlands.KTheory.ArchimedeanHilbertSymbol`). The L-group definitions derive the
  instance `[NeZero n]` required by `LGroup` from `hn`.
- Over \(\mathbb C\), Gan–Gao set \(\mu(\mathbb C)\) to be the trivial group, so in their
  text only \(n=1\) occurs, and Weissman (2014, §3.1) excludes \(F\cong\mathbb C\). This
  module uses the Library's `complexHilbertSymbol n` for every positive \(n\). Its target
  is `rootsOfUnity n ℂ`, the group of \(n\)-th roots of unity, and its value is always \(1\).
  Moore's Theorem 3.2 gives triviality of continuous Steinberg cocycles over \(\mathbb C\).
  The case \(n>1\) here applies the formulas of Gan–Gao §5.2 to the trivial Hilbert
  symbol, extending their degree-one complex case.

## The real case

- `realWeilPowerClass n : RealWeil →* UnitsModPow ℝ n` is the abelian coordinate
  `RealWeil.abelianCoordinate`, \(z j^b\mapsto(-1)^b|z|^2\), followed by the quotient map
  \(\mathbb R^\times\to\mathbb R^\times/\mathbb R^{\times n}\) (`realWeilPowerClass_apply`).
  Tate (§1.4.3) describes \(W_{\mathbb R}=\mathbb C^\times\cup j\mathbb C^\times\) and the
  reciprocity isomorphism \(r_{\mathbb R}:\mathbb R^\times\to W_{\mathbb R}^{ab}\) with
  \(r_{\mathbb R}(-1)=jW_{\mathbb R}^c\) and \(r_{\mathbb R}(x)=\sqrt x\,W_{\mathbb R}^c\)
  for \(x>0\), where \(W_{\mathbb R}^c\) is the closure of the commutator subgroup, the unit
  circle. Hence the projection \(W_{\mathbb R}\to W_{\mathbb R}^{ab}\to\mathbb R^\times\)
  sends \(j\) to \(-1\) and \(z\) to \(z\bar z=|z|^2\), which are the values of the abelian
  coordinate. Tate's description supplies this comparison with reciprocity. Lean uses
  the concrete homomorphism and proves its surjectivity.
- `realWeil_abelianCoordinate_surjective` shows that the abelian coordinate is onto.
  For \(x\neq0\) let \(z=\sqrt{|x|}\) as a complex unit. The witness is `RealWeil.ofComplex z`
  for \(x>0\) and `RealWeil.ofComplex z * RealWeil.j` for \(x<0\).
- `realWeilPowerClass_surjective` composes that surjection with the surjective quotient map.
- `realLGroupPairing n hn ε`, for a character `ε : rootsOfUnity n ℝ →* ℂˣ`, is the pairing
  on \(\mathbb R^\times/\mathbb R^{\times n}\) induced (`KTheory.pairingOnUnitPowerQuotient`)
  by `realHilbertSymbol n hn`, followed by `ε`. `realLGroupPairing_mk` gives its value
  \(\varepsilon((a,b)_n)\) on the classes of units \(a,b\). For \(n=2\) the symbol
  \((a,b)_2\) is \(-1\) exactly when \(a<0\) and \(b<0\). For \(n=1\) it is trivial.
- For an affine group scheme `G` over \(\mathbb R\) with split pinning `P`, a Weyl-invariant
  quadratic form `Q` and a lattice datum `𝔈 : LatticeDatum P Q E`,
  `RealLGroup n hn ε 𝔈` is `LGroup 𝔈 n h ζ ρ` with `h = realLGroupPairing n hn ε`,
  `ζ = dualCentreCharacter Q n` and `ρ = realWeilPowerClass n`.
  `realLGroupExtension n hn ε 𝔈` constructs
  \(1\to\overline G^\vee(\mathbb C)\to{}^L\overline G\to W_{\mathbb R}\to1\) with
  `DualGroupPoints Q n` as the kernel. It starts with the fundamental extension \(E_1+E_2\) of
  \(\mathbb R^\times/\mathbb R^{\times n}\) by
  \(\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\), pushes it out to the dual
  group via `dualCentreCharacter Q n`, then pulls it back along `realWeilPowerClass n`.
  `realLGroupKerSplitting n hn ε 𝔈` gives the canonical splitting over
  \(W_{\mathbb R,n}=\ker(W_{\mathbb R}\to\mathbb R^\times/\mathbb R^{\times n})\).
  `realLGroupExtension_rightHom_kerSplitting` states that it is a section there.

## The complex case

- `complexWeilPowerClass n : ComplexWeil →* UnitsModPow ℂ n` is the quotient map.
  The complex Weil group is \(\mathbb C^\times\) itself and its reciprocity map is the
  identity (Tate §1.4.3).
- `complexWeilPowerClass_ker` proves that for positive \(n\) the kernel is the whole group.
  Algebraic closure gives an \(n\)-th root of each nonzero complex number, which is
  itself nonzero.
- `complexLGroupPairing n ε` is the pairing induced by `complexHilbertSymbol n`, followed by
  `ε`. `complexLGroupPairing_apply` evaluates the pairing on quotient representatives
  and shows that it is constant with value \(1\).
- `ComplexLGroup n ε 𝔈`, `complexLGroupExtension n ε 𝔈` and `complexLGroupKerSplitting n ε 𝔈`
  are the group, the extension \(1\to\overline G^\vee(\mathbb C)\to{}^L\overline G\to
  W_{\mathbb C}\to1\) and the canonical splitting over the kernel of
  `complexWeilPowerClass n`, for `G` over \(\mathbb C\), as in the real case.
- `complexLGroupSplitting n ε 𝔈` is that splitting composed with the inclusion of
  \(W_{\mathbb C}\) into the kernel given by `complexWeilPowerClass_ker`.
  `complexLGroupExtension_rightHom_splitting` states that it is a section of the whole
  extension.

## Conventions

Gan–Gao regard the values of the Hilbert symbol as complex numbers, which corresponds to an
injective `ε`. The construction here accepts any homomorphism `ε`. The second twist \(E_2\)
pulls back the character extension along the map \(a\mapsto(b\mapsto h(b,a))\) on
\(F^\times/F^{\times n}\), with the argument order of equation (5.2). The first twist
\(E_1\) has cocycle \(c_1(a,b)(y)=h(a,b)^{Q(y)}\). Both twists are implemented in
`Langlands.Covering.BrylinskiDeligne.FundamentalExtension`.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), registered as
  `gan-gao-2018-langlands-weissman-program`. Section 3.1 (printed p. 204) specifies
  \(\mu(\mathbb C)=1\) and defines
  \((-,-)_n=(-,-)_F^{\#\mu(F)/n}\) for \(n\) dividing \(\#\mu(F)\). Section 5.2
  (printed pp. 213–215) gives \(E_1+E_2\), the pushout to \(\overline G^\vee\), the
  pullback along \(W_F\to F^\times/F^{\times n}\), and the canonical kernel splitting.
- John Tate, *Number theoretic background*, in *Automorphic Forms, Representations and
  L-Functions*, Proc. Sympos. Pure Math. 33, Part II (1979), registered as
  `tate-1979-number-theoretic-background`. Section 1.4.3 (printed p. 6, PDF p. 15 of
  `Part II.pdf`) gives \(W_{\mathbb C}\) and \(W_{\mathbb R}\) and their reciprocity maps.
- C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35
  (1968), registered as `moore-1968-group-extensions`. Definition 3.1 (printed p. 169)
  defines \(S(A)\). The definition of \(S_0(A)\) (printed p. 170) gives the real quadratic
  norm residue symbol as the mod-\(2\) reduction of the negative-pair cocycle and sets
  \(S_0(A)=0\) over \(\mathbb C\). Theorem 3.2 (printed pp. 171–172) gives
  \(S_0(A)=S(A)\) in both archimedean cases.
- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math.
  696 (2014), registered as `weissman-2014-split-metaplectic-groups`. Section 3.1
  (printed p. 103) sets up the L-group for a local field \(F\not\cong\mathbb C\).
