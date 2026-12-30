# Power traces on the Harris CM tower in the count chart

The three propositions in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart`
express Kottwitz's formula (5.5) at a small level `U`. Geometric Frobenius acts
at the place \(v_\theta\) of the normalized tower. Its trace is compared to the
power sum of the right-frame polynomial at \(\theta^c=\theta\circ\mathrm{conj}\).
All three use the same order of quantifiers and the same tower and coefficient
hypotheses as their respective `RightFrame` counterparts in
`HarrisTaylorCMKottwitzHeckeTraceInputs`, `HarrisTaylorCMKottwitzPowerTraceReduction`
and `HarrisTaylorCMKottwitzTraceIdentityInputs`. The change in the chart clause is
the argument of `IsKottwitzFramePolynomial`. This module states the propositions.

## Three forms of the trace

Fix the central simple unitary datum `D` with CM centre `F` over the totally
real `E`, the Harris signature charts `C` for the section `Φ` from `L` and `τ₀`,
and the geometric inputs of the normalized tower. These include the tensor,
Picard, duality, polarization, level and torsion comparisons, the representability
`q`, relative dual existence and geometry, and geometric rigidity at all small
levels. Fix the number field `K`, the finite-dimensional algebraic coefficient
representation `ρ`, and `U`. Write \(K_U\) for `(inverseOpposite U.obj).subgroup`.
Assume every nonzero element of `A` is a unit, \(3\le n\) or there is another real
embedding besides the distinguished one, and `ρ` is absolutely irreducible.
Take any admissible finite adelic representation `πf` over `K` that is
irreducible over its algebraic closure.

* `CMHarrisKottwitzHeckeTraceStatement` assumes \(\pi_f^{K_U}\ne 0\) and takes
  **every** `s`, `c`, `S₁` satisfying `IsCMHarrisKottwitzIsolatingHeckeDatum`.
  The combination \(h=\sum_{g\in s}c(g)[K_U g K_U]\) has trace one on the
  selected fixed space. Outside `S₁` each label lies locally in the projected
  level. In each degree, for every coefficient place and compatible scalar
  extension in the datum, the combination kills the fixed vectors of the other
  irreducible admissible representations with nontrivial multiplicity. The
  conclusion uses `CMHarrisKottwitzHeckeTraceAt`. The level invariants of the
  tower cohomology in degrees \(0\le i\le 2(n-1)\) are finite over \(K_\lambda\).
  For some embedding \(j:K_\lambda\to\mathbf C\) and all sufficiently large \(k\),
  \[
  \sum_i(-1)^i j\bigl(\operatorname{tr}(h_\lambda\circ\mathrm{Frob}_v^k)\bigr)
      =a\sum_{z\in\mathrm{roots}(j|_K P)} z^k .
  \]
  Roots are counted with multiplicity.
* `CMHarrisKottwitzFixedVectorPowerTraceStatement` assumes \(\pi_f^{K_U}\ne 0\)
  and uses `CMHarrisKottwitzAtPlaceTrace`. Here the left side uses powers of
  automorphisms of finite-dimensional \(K_\lambda\)-models in the same degrees.
  In each degree, **if** `CMHarrisLambdaTowerFixedVectorComparison` holds there,
  the model is isomorphic to the Hecke multiplicity space with the automorphism
  intertwining geometric Frobenius at `v`.
* `CMHarrisKottwitzPowerTraceIdentityStatement` uses those same models and
  permits zero fixed space. At each chart below it adds the implication
  \(a\ne 0\Rightarrow\) `c.IsSphericalIrreducible (AlgebraicClosure K) πp`.
  When this sphericity fails, it also requires the trace formula at \(v_\theta\)
  with \(P=1\) for every `θ` and allowed coefficient place. Its root sum is zero.

Each assertion asks for **one** signed integer `a` and one finite set `S` of
rational primes, chosen after the representation and, for the first assertion,
the isolating datum. They work simultaneously in both clauses below. The
coefficient quantifiers include every choice of the family of derived categories
of level sheaves at universe `wS` and of the derived category of coefficient
modules at universe `wR`.

1. For every `ℓ`, `λ` above it and finite set `T` of finite places of `ℚ`,
   there exist a rational place \(p\notin T\) distinct from `ℓ`, a place `v` of
   `F` above `p`, and a monic \(P\in K[X]\) of positive degree with \(P(0)\ne 0\)
   giving the stated trace at `v`. The avoidance set is arbitrary.
2. Take any prime \(p_0\notin S\) unramified in `F`, any unramified chart whose
   level splits off from \(K_U\), and any `πp` occurring in the specified tensor
   factorization of `πf` over `K`. For every `θ`, square root of the residue
   prime in the algebraic closure of `K`, and polynomial `P` satisfying
   `IsKottwitzFramePolynomial (θ.comp (starRingEnd ℂ))` for that component,
   the trace holds at `(harrisPlace p₀ θ (Φ C.distinguished)).1` for every
   `λ` over `ℓ` distinct below from `rationalPrimePlace p₀`.

## Origin and normalization

Kottwitz [I] §1 isolates the fixed-space constituent and normalizes its trace.
In §5 the projection on p. 661 and the spectral calculation (5.3)–(5.5) use
that trace and the vanishing on other contributing constituents. This accounts
for the generality of the isolating datum. The source computes all positive
powers. The trace predicates retain the eventual equality sufficient for
comparison of invertible operators. The auxiliary clause records the freedom
to choose a good prime and the coefficient-field assertion on p. 657. The
non-spherical clause follows the vanishing before (5.5), and the implication
for nonzero `a` is the support assertion of §6. These statements impose no
Frobenius weight bounds. The full moduli scheme carries the Hasse factor
\(|\ker^1(\mathbf Q,G)|\) of [P] (19.5), as in [HT] III.1. It is absorbed in
the signed integer relative to the single-copy normalization (19.6). The
statements specify `a` by its trace properties.

The right translations of [HT] use the action \(g\mapsto\operatorname{op}(g^{-1})\)
from ordinary coordinates. The lattice test of [P] §16 and the inverse datum
on p. 442 account for the frame convention. Separately,
`distinguishedEmbedding_harrisTaylorReflexToCM` and
`harrisTaylorReflexStructure_cmConjugation` identify the conjugation on the
reflex scalars. `harrisPlace_conjugatedBase` takes the count place to the
original tower place. Thus the normalized lift in `IsKottwitzFramePolynomialOver`
and its characteristic polynomial use exactly the index of the count test in
`RightFrame/HarrisTaylorCMKottwitzRegularLefschetz`. The coefficient embedding
`j` has its own quantifier. See [Frobenius places and right-frame tests](../../../../../notes/harris/cm-frame-frobenius-conventions.md).

For a split rank-three check, keep the factors \((w,\bar w)\) fixed and let
the Hodge multiplicities be \((2,1)\). The conjugated chart labels each
factor by the conjugate embedding, so the ordinary count matrices at power
one have determinant valuations \((1,2)\). With cubic character values
\((\zeta,\zeta^{-1})\) of order three, this gives the scalar \(\zeta^{-1}\).
The other ordering would give \(\zeta\). If the untwisted power sums are
\(1+p^k+p^{2k}\), a nonzero multiple of the first twisted sequence cannot
equal a fixed multiple of the second eventually. Cancelling the positive
sum at consecutive exponents would force \(\zeta^{-1}=\zeta\). This tests
the chart convention conditionally. It supplies no global occurrence claim.

## Sources

* [I] R. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), §1 pp. 654–657, §5 pp. 661–663
  (5.1)–(5.5), §6 p. 664, second paragraph.
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
* [P] R. Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS
  5 (1992), §5 pp. 390–391, §8 p. 400, §16 pp. 430–431, §19 p. 442 (19.5)–(19.6)
  and correction. `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
* [HT] M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple
  Shimura Varieties* (2001), III.1 pp. 90–92, especially Lemma III.1.2 and
  the level action, III.2 pp. 94–96 on coefficient sheaves.
  `harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
  `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
