# Proof of the two-model congruence–Lie comparison properties

`Langlands.GroupScheme.IntegralModel.truncatedCongruenceLieProperties.{u}`
proves `TruncatedCongruenceLiePropertiesStatement.{u}`. Let \(N\) be the
numerator model and \(M\) the denominator model. Write \(N_j,M_j\) for their
congruence subgroups and \(L_{N,j},L_{M,j}\) for their scaled Lie lattices.
Under the hypotheses of each clause, the comparison is the composition
\[
N_n \longrightarrow L_{N,n}/L_{N,m}
    \longrightarrow L_{N,n}/(L_{N,n}\cap L_{M,n})
\]
for positive levels \(n\le m\le 2n\) with \(L_{N,m}\subseteq L_{M,n}\).

## Proof

- `truncatedCongruenceLieSurjectivity` lifts an element of the target
  through the quotient projection by `Submodule.factor_surjective`.
  The one-model result `congruenceLieHom_surjective` lifts the resulting
  class to \(N_n\) over the Henselian base.
- `truncatedCongruenceLieKernel` uses the morphism \(M\to N\) of smooth
  models over the generic identity. It gives the inclusion
  \(L_{M,n}\subseteq L_{N,n}\) by `Hom.map_lieLattice_le` and multiplication
  by the level-\(n\) ideal power. The induced map on congruence points fixes
  their values in \(G(K)\). On a Lie quotient representative the differential
  is the identity by `GenericLie.map_id`. Thus `Hom.congruenceLieHom_naturality`
  takes the class of a representative from \(L_{M,n}\) to the class of that
  same vector in \(L_{N,n}/L_{N,m}\). The projected class vanishes exactly
  when its representative lies in \(L_{M,n}\), by `Submodule.Quotient.mk_eq_zero`.
  This puts \(M_n\) in the kernel. Conversely, for \(g\) in the kernel,
  choose a representative of its one-model Lie class in \(L_{M,n}\) and
  lift it to \(x\in M_n\) by one-model surjectivity for \(M\).
  Naturality makes the one-model values of \(g\) and \(x\) agree.
  By `congruenceLieHom_ker`, \(gx^{-1}\) lies in \(N_m\), which lies in
  \(M_n\) by hypothesis. Hence \(g\in M_n\).
- `truncatedCongruenceLieUnramifiedCompatibility` first proves that
  projection commutes with extension on the Lie quotients. By quotient
  induction, projecting and extending in either order gives the class of
  `GenericLie.baseChange` applied to the same representative. The proof
  then reassociates the homomorphisms and applies this equality and
  `congruenceLieUnramifiedCompatibility` for \(N\).

## Source

The argument uses Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(Cambridge, 2023), Proposition A.5.19(3), printed pp. 642–643 (PDF
pp. 673–674), and the two-model quotient step in the first paragraph of
the proof of Theorem 13.5.1, printed p. 475 (PDF p. 506).
Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
