# Joint spectral sums for a Hecke component

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 138–140, decomposes a fixed-radius distribution by its spherical characters in (3.3.1)–(3.3.4). In (3.3.10)–(3.3.15), pp. 143–145, one needs the contribution after combining classes and the distinction between the discrete spectrum and the other terms of the trace formula. `HeckeJointStatement` is a derived statement relating these two descriptions at zero height.

## Labels

Fix a stage `X` and a finite set `S` containing its exceptional places. `HeckeJoint` specifies an adelic twist with the prescribed automorphism and archimedean compact subgroup, spectral norms, and a compact open subgroup in the away group whose image is exactly the given outside level. The set `pairs` indexes an infinitesimal character and a character of the away Hecke algebra together. `label` extends the latter's double-coset values by zero off the away group, as in `Spectral.heckeLabel`. Each pair has a compatible Satake family giving those values on every single-place insertion outside `S`.

The radius is the norm of the imaginary part of the infinitesimal character. For any projection $p$ on families, `fibre p t c` consists of the pairs of radius $t$ whose families project to $c$. It can contain several infinitesimal characters for one family and several families in one class.

## Hypotheses

Assume `Spectral.FixedRadiusStatement`. The central subgroup of the test space is trivial, and the automorphism and twisting character of the normalized discrete datum agree with those of the stage and twist. Supply integrability for the level tests. At a real radius $t$ assume the following.

* The distribution $I$ has a level expansion `R` and class expansion `C` in the sense of `ExpandsAt` and `Expands`.
* For each level test the trace functions of the height variable satisfy `AbsoluteTraces` on the label image, separately for `mainOp` and each proper component of `piDisc`. Thus each trace function is integrable and the integrals of the absolute values are summable over labels.
* On that level $I$ equals `NormalizedDiscrete.atRadius` for these labels and this radius. Each individual zero-height coefficient at this radius transforms by the spherical character of its family under convolution. For each test only finitely many families occur among its nonzero coefficients at the radius.

These are analytic and spectral inputs. In particular the statement does not derive the trace estimates or the occurrence of the labels from the group.

## Conclusion

Take $T$ to be the fibre of an individual family, or the fibre obtained by passing to classes and then applying any map $q$ on classes. In the first case let $z$ be the corresponding value of `R` on the test. In the second take `X.component q C c` on the same test viewed in the global test space. The coefficients indexed by $T$ have sum $z$. Write $M_a$ and $P_{a,i}$ for the traces of the main and proper compressions at the pair $a$, where $i$ ranges over the finite dependent sum of Levi indices and regular classes. The asserted equality is

$$
z=\sum_{a\in T}\int M_a(p)\,dp
  +\sum_i w_i\sum_{a\in T}\int P_{a,i}(p)\,dp,
$$

with $w_i$ the given Levi coefficient for that regular class. Each series of integrated traces is absolutely convergent. The main term uses the compression on the discrete space, and each proper term uses its own compression.

The finite projected support permits spherical interpolation on its union with the support of `R` for the test. `FixedRadiusStatement` supplies the sum before interpolation, while `NormalizedDiscrete.coefficient_zero_split` gives the separation at each pair. The projection to classes then uses the regrouping in `Expands`. This argument requires no separation of individual infinitesimal characters by the spherical tests.
