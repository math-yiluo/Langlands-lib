# Trace coordinates for geometric semisimple support

This construction concerns the geometric classes underlying the support
conditions of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.5.1–2, pp. 119–122. It uses conjugacy over an algebraic
closure. Any further distinction between stable classes inside such a
geometric class requires additional information.

Let \(G\) be connected reductive over a field \(F\) of characteristic zero
and let \(\alpha\) be an automorphism of finite geometric outer order.
`coordinates` chooses a finite determining family of twisted traces after
extension to \(K=\overline F\). For any such family \(D\), `D.value`
evaluates its traces at extended rational points, giving a map
\(v\colon G(F)\to K^n\). `eq_iff_jordan` proves
\[
 v(x)=v(y)\quad\Longleftrightarrow\quad
 x_{\rm ss}\text{ and }y_{\rm ss}\text{ are twisted conjugate over }K.
\]

Indeed, `read_jordan` makes each entry constant on Jordan fibers. For a
semisimple point the geometric Borel pair in the definition of twisted
semisimplicity is preserved by the twisted adjoint automorphism of its
extension, by compatibility of inner automorphisms with base change.
`twistedClassZariskiClosed` then supplies the closed orbit hypothesis
of `Family.eq_iff_conj`. This gives the equivalence on semisimple points,
and evaluation at the rational semisimple parts gives the general case.

For a semisimple \(p\), `fiber` identifies the inverse image of
\(\{v(p)\}\) with `overSemisimple` for the geometric class of \(p\).
More generally, for any set \(O\) of semisimple representatives,
`preimage` identifies \(v^{-1}(v(O))\) with the set over the union of their
geometric classes. The proof uses `JordanParameter.preimage`, so the
representatives need neither be distinct modulo conjugacy nor exhaust a
nonempty set.
