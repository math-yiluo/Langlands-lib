# Aligning regular orbital measures with Levi images

Fix Levi induction $I$ and regular normalizations $M,N$ of the source
and target orbital bases. Suppose a regular stable class $\delta$ in
the Levi meets a regular ambient stable class $\epsilon$, in the sense
that the image of one lift lies in a member of $\epsilon$.

`LeviAlignedMeasuresStatement` uses the stable image, regular conjugator,
orbit separation, coset and Galois descent, frame change, index and frame
coverage, factorization and orbit coverage statements. The local orbit
counts agree. Moreover, there are a bijection $\varphi$ between the
ordinary orbits, a single target central element $z$ over the places,
and two nonzero complex numbers $\alpha,\beta$ with the following
properties for every source orbit $b$.

* A global Levi index and a point $x$ in its height domain represent
  exactly the tuple of the lift of $b$ specified by $M$.
* On $x$ and its image there are quotient measures $m,n$ obtained by
  moving the specified measures for $b$ and $\varphi(b)$. The source
  central multiplier is one and the target multiplier is $z$.
* `LeviInduction.PairedRatios` says that the two measures have orbital
  ratios $\alpha,\beta$ for $b,\varphi(b)$ respectively. For example,
  the integral with $m$ is $\alpha$ times evaluation of the source basis
  distribution. The orbit representatives and integrability are part of
  the orbital ratio conditions.

This compares the choices of lifts and normalizations in Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–22, (1.4),
(1.6), (1.7). It leaves the positive volume factor of parabolic
integration to be computed on these measures.
