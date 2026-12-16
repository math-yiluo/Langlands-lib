# Compact restriction on two conjugacy classes

Fix a number field \(K\) and one infinite place model \(P\). Write \(r(g)=\sqrt{|\det g|}\) in model coordinates and \(d=2[K:\mathbb Q]\). The map `splitParameter P x y` is the positive real unit with value
\[
  \exp(\log r(y)-\log r(x))^d .
\]
It is continuous in \(y\). For \(y=z(t)g^{-1}xg\), where \(z\) is the positive scalar section at this place, it gives \(t\). Indeed, conjugation preserves the radius and the section multiplies it by the positive \(d\)-th root of \(t\). This uses `modelIso_splitScalar` and `radius_dilate`.

`compact_restriction` uses this observation for any two tuples \(x,y\) of infinite matrices and any compactly supported joint source. Project its closed support to the chosen coordinate. On the conjugacy class of \(x\), nonzero integrands require the parameter to lie in the image of this compact projection under `splitParameter` based at \(x_P\). For the class of \(y\), the source is evaluated after the point substitutions of the matching operators. Pull the compact projection back by the proper substitution at \(P\). By `MatchesSplitScalar`, membership in the resulting compact set bounds \(t^n\) via `splitParameter` based at \(y_P\). Applying the positive \(n\)-th root gives another compact parameter set.

The union works on both classes, for every conjugator. Restricting the scalar measure to this union leaves both integrals unchanged by pointwise vanishing on its complement. No exchange of orbital and scalar integrals is needed.
