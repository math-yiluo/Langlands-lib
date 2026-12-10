# Elementary functions on a group and on a cyclic component

`elementarySupport K M t σ` is the set of points \(k^{-1}mt\sigma(k)\) with
\(k\in K\) and \(m\in K\cap M\). For the identity automorphism this is the
ordinary conjugation saturation. With a twist, the variable is the group
coordinate of the generator component.

For a closed Levi and a continuous automorphism, `isCompact_elementarySupport`
uses the compact product \(K\times(K\cap M)\). Given that the saturation is
open, `elementaryTest` is its Schwartz–Bruhat indicator divided by the measure
of \(K\). The measure used for the volume is the same group measure used for
integration against the test.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed p. 520.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
