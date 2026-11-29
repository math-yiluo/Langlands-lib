# Properties of the congruence–Lie map with a second model in the denominator

The module `Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationStatements`
states three properties of the projected congruence–Lie homomorphism
`truncatedCongruenceLieHom` of the module
`Langlands.GroupScheme.IntegralModel.CongruenceLieTruncation`, and their
conjunction. It states them and does not prove them.

## Setting

Let \(R\) be a local domain with fraction field \(K\), \(G\) an affine group
scheme over \(K\), and \(M,N\) integral models of \(G\) over \(R\). For a
positive integer \(j\) write \(M_j,N_j\subseteq G(K)\) for the level-\(j\)
congruence subgroups (`congruenceSubgroupAt j`) and
\(L_{M,j}=\mathfrak m^j\operatorname{Lie}(M)\),
\(L_{N,j}=\mathfrak m^j\operatorname{Lie}(N)\) for the scaled Lie lattices
(`lieLatticeAt j`) in the Lie algebra of \(G\). Every statement takes
positive integers \(n\le m\le 2n\), a smooth model \(N\) (the numerator)
and the inclusion \(L_{N,m}\subseteq L_{M,n}\). From these data
`truncatedCongruenceLieHom hN hnm hm hL` is the homomorphism
\[
N_n\longrightarrow L_{N,n}/L_{N,m}\longrightarrow L_{N,n}/(L_{N,n}\cap L_{M,n}),
\]
the canonical congruence–Lie homomorphism `N.congruenceLieHom` of \(N\)
followed by the linear projection. The target is the additive group of the
module `N.truncatedCongruenceLieQuotient M n`, written multiplicatively.
All rings, fields and group schemes are in one universe `u`.

## The statements

- `TruncatedCongruenceLieSurjectivityStatement`: if \(R\) is a Henselian
  local domain (`HenselianLocalRing R`), the projected homomorphism is
  surjective. No hypothesis is placed on \(M\).
- `TruncatedCongruenceLieKernelStatement`: let \(R\) be a Henselian local
  domain and \(M\) also smooth. Assume a model morphism
  \(\varphi\colon M\to N\) (`M.Hom N (𝟙 G)`) whose generic fibre is the
  identity of \(G\) under the two identifications with \(G\). Assume also
  \(N_m\subseteq M_n\). Then the kernel of the projected homomorphism is
  \(M_n\), viewed inside \(N_n\)
  (`(M.congruenceSubgroupAt n).subgroupOf (N.congruenceSubgroupAt n)`).
  Since the generic map is the identity, \(\varphi\) carries \(M_n\) into
  \(N_n\) (`Hom.map_mem_congruenceSubgroupAt`) and \(L_{M,n}\) into
  \(L_{N,n}\) (`Hom.map_lieLattice_le`).
- `TruncatedCongruenceLieUnramifiedCompatibilityStatement`: let \(F\) be a
  nonarchimedean local field of either characteristic
  (`IsNonarchimedeanLocalField F`), \(R=\mathcal O_F\) and \(K=F\). Let \(K'\) be the
  fixed field of inertia in a separable closure of \(F\)
  (`inertiaFixedField F`), the maximal unramified extension, with valuation
  ring \(\mathcal O_{K'}\) (`fixedFieldIntegers F`). Write \(M',N'\) for the
  base changes `baseChangeUnramified` of \(M,N\) to \(\mathcal O_{K'}\),
  which are integral models of \(G_{K'}\). Assume
  \(L_{N',m}\subseteq L_{M',n}\) as well as \(L_{N,m}\subseteq L_{M,n}\).
  The statement does not derive the first inclusion from the second.
  \(N'\) is smooth by `isSmooth_baseChange`. Then the square
  \[
  \begin{array}{ccc}
  N_n & \longrightarrow & L_{N,n}/(L_{N,n}\cap L_{M,n})\\
  \downarrow & & \downarrow\\
  N'_n & \longrightarrow & L_{N',n}/(L_{N',n}\cap L_{M',n})
  \end{array}
  \]
  commutes. The horizontal arrows are the projected homomorphisms of
  \(N\) and \(N'\). The left arrow is the extension of congruence points
  `N.unramifiedCongruenceSubgroupExtend n`, the restriction of
  \(G(F)\to G(K')\). The right arrow is the
  \(\mathcal O_F\to\mathcal O_{K'}\)-semilinear map
  `N.unramifiedTruncatedCongruenceLieQuotientMap M n` induced by extension
  of generic tangent vectors.
- `TruncatedCongruenceLiePropertiesStatement` is the conjunction of these
  three statements. Each clause carries its own hypotheses.

## How the statements follow from Proposition A.5.19(3)

These statements are not printed in the source in this form. They isolate
the step of the proof of Kaletha–Prasad Theorem 13.5.1 that passes from one
model to two. The following derivation from Proposition A.5.19(3) is their
mathematical justification. For a smooth model it gives the kernel
\(N_m\) of `N.congruenceLieHom`, its surjectivity over a Henselian base,
its functoriality in the model and its compatibility with coefficient
extension. The Library states these as `CongruenceLieInjectivityStatement`,
`CongruenceLieSurjectivityStatement`, `CongruenceLieFunctorialityStatement`
and `CongruenceLieUnramifiedCompatibilityStatement`.

- Surjectivity: `N.congruenceLieHom` is surjective, and so is the
  projection.
- Kernel: for \(g\in M_n\), functoriality along \(\varphi\) shows that the
  value of `N.congruenceLieHom` at \(g\) is the class of an element of
  \(L_{M,n}\subseteq L_{N,n}\), so \(g\) lies in the kernel. Conversely,
  suppose the value at \(g\in N_n\) is the class of some
  \(Y\in L_{N,n}\cap L_{M,n}\). Surjectivity for \(M\) gives \(h\in M_n\)
  whose value under `M.congruenceLieHom` is the class of \(Y\).
  Functoriality then shows that \(g\) and \(h\) have the same value under
  `N.congruenceLieHom`. Hence \(gh^{-1}\in N_m\subseteq M_n\), and
  \(g\in M_n\).
- Unramified compatibility: the square for `N.congruenceLieHom` commutes,
  and both projections send the class of a tangent vector to the class of
  its scalar extension.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (Cambridge, 2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`. The
authors' corrections, version of 1 November 2024
(`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`), have no
entry for Theorem 13.5.1 or Proposition A.5.19.

- Theorem 13.5.1 and the first paragraph of its proof, printed pp. 474–475
  (PDF pp. 505–506). Under condition (2), \(r=r_0+n\) with
  \(0\le r_0<1\) and \(s\le r_0+2n\). The proof applies Proposition A.5.19
  to the model \(\mathcal G_{x,r_0}\) to obtain
  \(G(k)_{x,r_0+n}/G(k)_{x,r_0+2n}\cong
  \mathfrak g(k)_{r_0+n}/\mathfrak g(k)_{r_0+2n}\). It then uses
  functoriality for \(\mathcal G_{s_0}\to\mathcal G_{r_0}\), where
  \(s_0=s-n\), to obtain
  \(G(k)_{x,r}/G(k)_{x,s}\cong\mathfrak g(k)_{r}/\mathfrak g(k)_{s}\). In
  the notation above \(N\) is the model at \(r_0\), \(M\) the model at
  \(s_0\) and \(m=2n\). The morphism \(\varphi\) is
  \(\mathcal G_{s_0}\to\mathcal G_{r_0}\). The inclusions
  \(L_{N,2n}\subseteq L_{M,n}\) and \(N_{2n}\subseteq M_n\) correspond to
  \(\mathfrak g(k)_{r_0+2n}\subseteq\mathfrak g(k)_s\) and
  \(G(k)_{x,r_0+2n}\subseteq G(k)_{x,s}\). Together the kernel and
  surjectivity statements give an isomorphism
  \(N_n/M_n\to L_{N,n}/(L_{N,n}\cap L_{M,n})\). In the source's setting
  this is the isomorphism
  \(G(k)_{x,r}/G(k)_{x,s}\to\mathfrak g(k)_r/\mathfrak g(k)_s\). Part (1)
  of the theorem asks for compatibility with unramified extensions, which
  the third statement expresses for the maximal unramified extension.
- Proposition A.5.19(3), printed pp. 642–643 (PDF pp. 673–674): for
  \(2n\ge m\ge n>0\) the injective homomorphism
  \(\mathcal G(\mathfrak m_R^n)/\mathcal G(\mathfrak m_R^m)\to
  (\operatorname{Lie}(\mathcal G)\otimes\mathfrak m_R^n)/
  (\operatorname{Lie}(\mathcal G)\otimes\mathfrak m_R^m)\), surjective for
  local Henselian \(R\) and functorial in \(\mathcal G\) and \(R\). The
  statements here use the coefficient ring equal to the base.
