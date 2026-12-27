# Coefficient maps for the action on a proper family

`ProperEvaluationStatement` specifies the maps of coefficients in
`ActionCubeStatement`. It is a derived compatibility for the product
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2,
p. 117, before applying the trace.

Fix a prime \(\ell\) and a field \(k\) of positive characteristic
different from \(\ell\). All schemes are separated of finite type
over \(k\), and all maps are over \(k\). Work with bounded constructible
\(\overline{\mathbf Q}_\ell\) complexes. For proper \(f:X\to S\),
write \(A=f_!\mathbf 1_X\).

* Given proper \(f':X'\to S'\) and maps \(t:X'\to X\), \(r:S'\to S\)
  with \(ft=rf'\), there is exactly one \(b:r^*A\to f'_!\mathbf 1_{X'}\)
  satisfying `IsEvaluationMap`. This means that applying \(f'^*\)
  to \(b\) and then evaluating by the counit agrees with pulling the
  original evaluation back along \(t\), using the canonical pullback
  and unit comparisons. For a cartesian square every such \(b\) is an
  isomorphism.
* For \(t,r\) identities and \(f'=f\), the canonical identification
  \(u:\mathrm{id}_S^* A\to A\) satisfies that evaluation equation.
* For \(g:G\to S\), \(g':G'\to S\) and \(h:G'\to G\) with \(gh=g'\),
  the map `actionComparison` obtained from \(u\) is the canonical
  \(h^*g^*A\to g'^*A\), the inverse of `actionTriangle`.

These assertions use the proper adjunction for \(f'\), representability
of evaluation on a product, and the identity laws for pullbacks. No
smoothness or properness of the parameters \(g,g'\) is required.
