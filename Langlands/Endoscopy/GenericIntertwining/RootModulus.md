# The positive half modulus in measured root coordinates

In the rank-one steps of the nonarchimedean reduction of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3 and §2.7, the transformation law of normalized induction involves the positive half of the Haar modulus. This calculation gives the `RootTorus` hypotheses for split and multipliable roots when their coordinates carry the indicated measures to regular Haar measures of the full radicals.

`RadicalMeasure.torus` takes a compactly supported continuous function with nonzero Haar integral on the radical. The integral after inverse conjugation equals the original integral times the normalizer character. Its nonvanishing ensures integrability also in the transported coordinates. The coordinate change of variables now determines the normalizer character by cancellation. When this factor is $|a|^2$, taking the positive square root gives `TateRecovery.absPower a 1`.

* `RadicalMeasure.split` uses $x\mapsto a^{-2}x$ and the additive Haar scaling law.
* `RadicalMeasure.unitary` uses the two coordinates of the unitary unipotent group. The first is multiplied by $\bar a/a^2$, the trace-zero coordinate by the reciprocal norm of $a$. Fubini applies to both pullbacks. The change of variables on the trace-zero line, followed by the one on the extension field, contributes $|a|_E$ twice.

Only the measure class up to a constant affects this calculation, since the same nonzero integral occurs on both sides. The precise Haar normalizations in the Jacquet and Weyl integrals are still required for the coefficient. Diagonal membership in the Levi and unimodularity of the radical are inputs here.
