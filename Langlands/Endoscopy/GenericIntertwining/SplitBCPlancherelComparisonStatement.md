# The tempered Plancherel comparison for split symplectic and odd orthogonal groups

`Langlands.Endoscopy.GenericIntertwining.SplitBCPlancherelComparisonStatement`
states the meromorphic return identity for the standard Levi \(M\) of any
cuts \(c\) in \(G=\mathrm{Sp}_{2n}(F)\) or \(\mathrm{SO}_{2n+1}(F)\),
where \(F\) is a \(p\)-adic field. Let \(S\) be `parabolicsWithLevi` for
the standard parabolic family and \(M\). Given \(Q,Q'\in S\), the
conclusion `SameLeviFamily.PlancherelOn` gives an open dense set of
parameters \(s\) on which every section \(f\in I_Q(\pi_s)\) satisfies
\[
 J_{Q\mid Q'}(\pi_s) J_{Q'\mid Q}(\pi_s)f
   = r_{Q\mid Q'}(\phi_s)\,r_{Q'\mid Q}(\phi_s) f.
\]
The open set can depend on the ordered pair of parabolics. It is common
to all sections for that pair. Specialization at a point requires
separate regularity information. In particular the formula gives no
specified values at zeros of the meromorphic denominators.

## Representation and parameter

Write \(m=n-c.\mathrm{last}\) and \(N=2n+1\) in the symplectic case,
\(N=2n\) in the odd orthogonal case. The representation \(\pi\) is
identified by `SplitBC.IsTemperedLeviParameter` with the external tensor
product of the general linear representations \(\tau_k\) and a residual
representation \(\sigma\) on \(G_m(F)\). The general linear parameter
on each positive coordinate block and its dual on the mirror block are
read from the restricted standard weight spaces \(X\). A full geometric
correspondence `cGL` satisfying `IsFullCorrespondence` is supplied.
`GLNormalization.artinMap F cGL` precomposes it with parameter duality.
This same map is used throughout the packet and induction conditions.

The zero space \(X_0\) is a standard parameter of the tempered class
`ψL`. Through `eL m ψL`, the representation \(\sigma\) must represent an
occurrence in the packet of this very class. All such occurrences are
allowed. Here genericity means triviality of the extra Arthur factor.
In particular the statement imposes no Whittaker condition on \(\sigma\).

## Lower-degree hypotheses

One local system `L` and one family of point identifications `eL` serve
throughout. The following hypotheses have strict bound \(N\).

* `TemperedStandardLiftBelow` ties the principal transfer data of the
  ordinary table at tempered keys to the general linear correspondence
  in positive degree and to the Whittaker twist for the specified
  additive character.
* `ComponentTemperedPacketsBelow` requires the character relations and
  component-tempered, multiplicity-free packet support with character
  labeling at tempered parameters.
* `SplitBC.TemperedInductionBelow` gives uniqueness of the standard
  parameter class for a concrete member. It requires either discreteness
  modulo center or an embedding into normalized induction with discrete
  residual member and compatible block sum.
* `SplitBCGenericGlobalizationBelow` requires a discrete globalization
  with a generic global parameter matching the finite spherical data
  away from the distinguished place \(u\), and the local general linear
  components at \(u\). For that same family the first conjunct of
  `IsGenericGlobalParameter` gives \(0<N_j\) for every \(j\). The
  family may be empty in standard degree zero.
* `IsLocalGlobalCompatible` identifies an occurrence at \(u\) with
  standard parameter the sum of those general linear parameters.
  The preceding positivity proofs supply the degree arguments of
  `IsGLParameterOf` for all the summands.
  Uniqueness above connects that class with the one used in the
  normalizing factor.

For a proper Levi the residual degree is \(N-2c.\mathrm{last}<N\).
Further induction in the residual group decreases it again. When \(M=G\),
the pair in \(\mathcal P(M)\) is diagonal and no classification of the
ambient group is assumed.

## Measures, parameters and factors

`splitBCBlockValuation` reads the orders of all block determinants.
For \(q\) the residue cardinality and \(H\) this vector of orders,
`unramifiedTwist` multiplies \(\pi(x)\) by
\(\exp(-\log(q)\sum_i s_i H_i(x))\). The index set includes the mirror
blocks. `ExponentsMatch` uses an element of order one and tests these
characters on split central cocharacters, fixing the exponents of the
weight data.

The subgroup \(K\) is compact open with \(G=QK\) for every \(Q\in S\).
`MeromorphicOn` expresses meromorphy using flat families on \(K\).
`RealizesOn` identifies the operator for each pair on some nonempty open
set with the integral on
\((N_Q\cap N_{Q'})\backslash N_{Q'}\), for `splitBCArthurMeasure`.
This uses the split root vectors and the Haar measure `μF` self-dual for
the given character \(\psi\). `IsBaseCharacter` identifies the character
in `C` with \(\psi\) on the base field in the common closure.

For the ordered pair `Q Q'`, `normalizingFactor` takes the product over
separating root Levis of the factors for the corresponding weights of
the source nilradical. `BlockPairs` requires the Weil–Deligne pairs for
the mixed tensors or signed squares of the same \(X\), in the
`artinFactorPair` convention. For one continuous pair \(A\) at exponent
\(t=\sum_i s_i\beta(\mathrm{wt}_i)\) the factor is
\[
 \frac{L(t,A)\,\epsilon(t+1/2,A,\psi)}
      {\epsilon(t,A,\psi)\,L(1+t,A)}.
\]
Here `pairL` uses the geometric Frobenius of `C`, and the epsilon
values use its local constant system and self-dual measure. The formula
uses both orders of the normalizer and involves no choice of a square root
of the Plancherel scalar.

## Source and scope

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), Theorems 1.5.1–2, pp. 42 and 46, and §2.3,
pp. 80–86. The comparison is the specialization \(P''=P\) of (2.3.9)
after inserting (2.3.8) and clearing normalizers. Arthur reduces to
(2.3.11), globalizes the factors together in Lemmas 2.3.2–3, then uses the
global functional equation (2.3.12), factorization (2.3.13)–(2.3.14),
the comparisons at other places (2.3.15), and the scalar functional
equation (2.3.16). These analytic steps belong to the derivation of the
comparison. The module states the result without proving it. It covers
tempered parameters only.

Literature `arthur-2013-endoscopic-classification`, PDF pp. 58, 62,
96–102, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
