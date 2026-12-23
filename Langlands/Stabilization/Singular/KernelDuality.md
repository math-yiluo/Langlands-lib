# Image of the two kernels in (6.4.1)

`KernelDualityStatement` is the cohomological comparison in the proof of
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.6,
pp. 382–384. Fix an adelic element and a compatible transporter representative.
The twisted evaluation maps the intersection of the kernels of (6.6.2) and
(6.6.3) onto precisely the kernel of the projection (6.5.1). The latter is
restriction along the inclusion of locally liftable components, using the
same component identification $e$ as in the evaluation law.

## Specialized duality hypotheses

Let $D$ be the simply connected derived group and write $D_\gamma$ and
$G_\gamma$ for the centralizers in $D$ and $G$. The centralizer in $D$ means
the preimage under $d:D\to G$ of the stabilizer of $\gamma$. All cohomology
conditions below use actual locally constant cochains as in `CocycleLocalization`.
The hypotheses in `KernelDualityLaws` are the following parts of reductive
cohomological duality.

* `LocalDualityAt` uses (1.2.1) at $D_\gamma$ and $G_\gamma$, in the coordinates
  of the reference dual centres. The maps are pointed, the derived evaluation
  agrees on equivalent representatives, and the square for the normal inclusion
  commutes. Its dual arrow is projection from the full dual centre to the
  relative one. Values of the maps outside their indicated cocycles play no role.
* `FiniteDualityAt` uses surjectivity for $D_\gamma$, detection of the trivial
  class for $G_\gamma$, and Kneser's vanishing for $D$ at each finite place.
  These are the finite-place inputs of Theorem 1.2, p. 368 and §6.6, p. 383.
* `CentralizerDirectSum` uses the direct sum description of §2.3, p. 376.
  At $D_\gamma$ it requires finite support on classes and realization of
  any family at finitely many finite places with trivial classes elsewhere.
  At $G_\gamma$ and $D$ it requires detection of the distinguished class by
  localization. Complex places have trivial Galois group.
* `evaluation` uses the definition of (2.3.1) at the twist in (6.4.1).
  After inverse transporter conjugation, evaluate on a globally fixed point
  by multiplying its local evaluations at the finite places supporting the
  class and at all real places. The formula permits any finite set containing
  the finite support.

The hypotheses do not assert a description of the image of either kernel.
In particular, the direct sum assertion prescribes classes before imposing
any condition on their images in the other two groups.
