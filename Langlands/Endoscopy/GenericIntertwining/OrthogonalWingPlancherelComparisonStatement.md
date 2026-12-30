# Plancherel comparison for split even orthogonal wing Levis

`OrthogonalWingPlancherelComparisonStatement` asserts that for every
\(P,Q\in S\), on a dense open set of complex block parameters \(s\),
\[
  J_{P\mid Q}(\pi_s)\,J_{Q\mid P}(\pi_s)f
    = r_{P\mid Q}(s)\,r_{Q\mid P}(s)f
    \qquad(f\in I_P(\pi_s)).
\]
This is `SameLeviFamily.PlancherelOn`. The open set may depend on \(P,Q\)
and works for every smooth section. Values assigned at poles are outside
the scope of this meromorphic identity. Specialization requires regularity.

## The two groups and their inducing data

Work over a finite extension \(F\) of \(\mathbf Q_p\). Choose a square root
\(a\in F\) of the nonzero discriminant parameter \(d\). The flag
`⟨c, some a⟩` ends in a maximal isotropic subspace. The choice of \(a\)
selects its wing. In the first conjunct the ambient matrix group is
\(SO_{2m+2}\), in the second it is \(O_{2m+2}\). In both, the Levi \(M\)
is the product of the general linear groups for the successive blocks of
`c.finish`. The full group uses `Even.fullParabolic` with the structural
proof `hf` supplied, for example, by `Even.fullParabolicStatement` in
`Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof`.

Only the full group requires `c.last < m`. If the cuts reach \(m\), the
connected Levi can have a last block of size one. The full group uses the
flag with the wing erased in this case, and the residual group is \(O_2\).
That case belongs to the block inducing model. The set \(S\) in each
conjunct is `parabolicsWithLevi std M`, the simultaneous conjugates of
standard Levi, parabolic and radical with the specified Levi \(M\).

`IsTemperedWingLeviParameter` and `IsTemperedFullWingLeviParameter` identify
\(\pi\) with the inducing model on the tensor product of the \(\tau_k\).
The parameter space `X` on each restricted wing axis carries the tempered
parameter of the corresponding \(\tau_k\), and the opposite space carries
its dual up to equivalence. The zero weight space has dimension zero.
`IsFullCorrespondence` concerns the geometric GL correspondence `cGL`.
The predicates take `GLNormalization.artinMap F cGL`, which precomposes
it with parameter duality. There is no residual packet to choose.

## Integral and normalizing factor

Use the unramified twists \(\pi_s\) from the block valuations and the
residue cardinality of \(F\). The subgroup \(K\) is compact open with
\(G=PK\) for every \(P\in S\). The two hypotheses on \(J\) are
`MeromorphicOn` (an entire denominator per entry and finite flat expansions
after clearing it away from its zeros) and `RealizesOn` (agreement with
the integral on a nonempty open set per entry). The quotient has its
Borel structure. The measure is `evenOrthogonalArthurMeasure` or
`fullOrthogonalArthurMeasure` with the same self-dual Haar measure on \(F\).
`IsBaseCharacter` identifies the character for this measure with the one
in `C` on the base field.

The frame uses a root \(\rho\) of \(d\) in the splitting field \(L\).
`ExponentsMatch` tests the block characters on the split center using
the image of a valuation-one element of \(F\). For a separating weight
\(\beta\), put \(t=\sum_i s_i\beta(\mathrm{wt}_i)\). `BlockPairs` fixes
the continuous Weil–Deligne pair \(A\) up to equivalence by the mixed
tensor or exterior square of the parameter spaces, in the `artinFactorPair`
convention. Its contribution to `normalizingFactor` is
\[
  \frac{L(t,A)\,\epsilon(t+1/2,A,\psi)}
       {\epsilon(t,A,\psi)\,L(1+t,A)}.
\]
Here `pairL` uses geometric Frobenius. The product uses the weights in the
source nilradical for the root Levis separating the ordered pair.

## Origin and scope

Taking the last parabolic equal to the first in (2.3.9) and clearing the
two scalar factors in (2.3.8) gives the displayed return product. Neither
an inverse formula nor any normalized product law occurs among the inputs.

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), §2.3, pp. 80–86, especially (2.3.3)–(2.3.4),
(2.3.7)–(2.3.9) and Proposition 2.3.1, supplies the connected normalization.
For the full group conventions see Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.2, pp. 16–17, §1.7, p. 24, and §A.6,
p. 151. For a full wing Levi the parabolics lie in the determinant-one
subgroup. Restricting sections to each of its two right cosets gives the
connected integral separately on each coset, since the integration uses
the same unipotent radicals and root measures. This explains the full group
formulation. The module states the two assertions without proving them.
