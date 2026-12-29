# Ambient root values on the endoscopic Lie algebra

`AmbientSpectrumStatement` gives an invariant for truncating ordinary
Lie transfer sums in the argument of AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3. Retaining
or discarding a whole reverse fibre preserves cancellation in its sum.

Let \(C\) be an ordinary context over a field with algebraically closed
extension \(K\). Suppose its cocharacter identification carries coroots
and the corresponding root functionals as specified by `CarriesRoots`.
There are a pinned torus isomorphism \(a:T_H\to T_S\) inducing the given
cocharacter identification and a set valued function \(\sigma\) on the
rational Lie algebra of \(H\) with the following properties.

* If \(y\) is geometrically conjugate to a pinned tangent \(v\), then
  \(\sigma(y)\) is the set of values at \(v\) of the differentials of
  all roots of \(S\) pulled back along \(a\). Repetitions are ignored.
  For such \(y\), membership in the geometric row locus is equivalent to
  \(0\notin\sigma(y)\).
* The set is constant on stable classes in the target.
* If two diagrams have the same rational source element, their target
  elements have the same set of values.
