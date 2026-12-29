# Regular stabilization of SL₂ for general elliptic triples

The module `Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.SpecializationProof`
proves [`GaloisTransfer.SL2.SpecializationStatement`](Specialization.md) in the theorem
`GaloisTransfer.SL2.specialization`. For a given transfer index, the proof identifies
the matching equations and expands both sides of regular stabilization in trace
coordinates. The identity triple contributes half the stable mass, and each
quadratic extension contributes one quarter of its weighted torus sum.

The proof uses the following results directly.

* `globalObstruction`, the [global obstruction theorem](../../GlobalObstructionProof.md)
  for strongly regular elliptic classes
* `normalization`, the proof of the [normalization comparison](../../SL2/Normalization.md)
  `SL2.NormalizationStatement`
* `orbital`, the proof of the [orbital form](../../SL2/Orbital.md) `SL2.OrbitalStatement`
* `labesseLanglands`, the proof of the [Labesse–Langlands identity](../../SL2/LabesseLanglands.md)
* `determinant`, the proof of the [determinant description](../../SL2/Determinant.md)
* `strongIndex`, the proof of the [strong index](../../SL2/StrongIndex.md) `SL2.StrongIndexStatement`

The global Tate–Nakayama hypothesis of the statement is passed on to
`globalObstruction`. Following [the statement](Specialization.md), we write
\(v_t\) for `traceVolume I V t`, \(O_{t,a}\) for `N.value f t a`, \(S_t\) for
`N.stable f t`, \(b_E\) for `B.mass T E` and \(h_E(z)\) for
`torusValue (B.torusTests T) E z`.

The statement supplies a [transfer index](Transfer.md) `B` for the section
\(R\) of general elliptic triples. Its class parametrizations and pair relations
give the two cases of matching. To compute the relative Tamagawa factors and
the Kottwitz coefficients, we apply [`coefficients_of`](TransferCoefficient.md)
to this same index with [`regularCoefficient`](../RegularCoefficientProof.md),
[`endoscopicPairCorrespondence`](../EndoscopicPairCorrespondenceProof.md)
and `strongIndex`. This proves the coefficient part of the transfer formula
for `B` independently of the construction of an index.

## The torus evaluation

The second assertion of the specialization is `SpecializationProof.TorusEvaluation`.
On the triple of a quadratic extension \(E\), the normalized stable orbital integral
at a regular point \(z\) is \(b_E h_E(z)/2\). The theorem
`SpecializationProof.torusEvaluation` combines the orbital evaluation with
the computation of the relative Tamagawa factor.

* `TransferIndex.stableOrbital_torus_eq` of the module
  [`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TorusEvaluation`](TorusEvaluation.md),
  which gives \(b_E h_E(z)/\tau_1\), with \(\tau_1\) the relative Tamagawa factor of
  the dual torus of the class representative
* `tauOne_eq_two` of the module [`Langlands.Stabilization.Elliptic.SL2.TorusTau`](../../SL2/TorusTau.md),
  which gives \(\tau_1=2\).

The second applies because the torus inclusion of the representative is an
isomorphism (`TorusOrbital.isIso_inclusion`). The points of a group isomorphic to
the norm-one torus commute (`points_comm_of_iso`).

## The obstruction character as a quadratic sign

`sign_eq_one_or` and `sign_eq_one_iff` read off the determinant description at a
regular norm-one point \(z\). The quadratic sign of an adelic class is \(\pm1\).
It is \(1\) exactly on the image of the localization map, which is injective.
`relabel_mem_range_iff` preserves this image under relabelling.
`character_of_card_two` combines the [two character lemmas](../../SL2/ObstructionProof.md)
`character_sign_of_card_eq_two` and `character_eq_one_iff_of_card_eq_two`.
A character of a group of order two is
trivial exactly when its value at the nontrivial element is \(1\), and that this
value is \(\pm1\).

`setting_datum_isRegularElliptic` verifies regular ellipticity for the identity
twisting. Quasi-splitness gives connected reductivity. The strong index gives
simple connectedness of the derived group for every choice, and the given cover
identifies the derived subgroup. The strong representative supplies the centralizer
and ellipticity conditions. The identity witnesses trivial twisted discrepancy.

`obs_eq_sign` combines these. The global obstruction statement, applied to the
datum of a strong class \(z\), says that the selected obstruction character at an
adelic class \(a\) is trivial exactly when \(a\) is rational. When the Kottwitz
group has order two, the value of the character at the nontrivial element
\(\kappa\) is therefore the quadratic sign \(\epsilon_z(a)\), with \(a\) relabelled
to the geometric fibre of the norm-one point.

## The κ-orbital integrals in trace coordinates

`kappaOrbital_one` identifies the κ-orbital integral at \(\kappa=1\) with the
stable orbital integral. With the normalization comparison this gives
\(v_t S_t/2\) at the strong class of a trace \(t\).

`kappaOrbital_torus` treats the nontrivial \(\kappa\) at the trace
\(t=I.tr(E,z)\). By `obs_eq_sign` every term is \(\epsilon_z(a)\) times the
normalized orbital integral. The normalization comparison writes that integral as
\(v_t O_{t,a}/2\). The finite sum over adelic classes is a `tsum` because
\(O_{t,\cdot}\) has finite support. So the κ-orbital integral equals
\(v_t\left(\sum_a \epsilon_z(a)O_{t,a}\right)/2\).

## Matching

The strong index shows that the Kottwitz group of every strong class at a
nonsplit trace has order two, so it has a unique nontrivial element.
The transfer index parametrizes the classes of the identity triple by traces
\(t\) and those of the triple of \(E\) by regular norm-one points \(z\).
It identifies their respective pairs as \((e(t),1)\) and
\((e(I.tr(E,z)),\kappa)\) with \(\kappa\neq1\).

So `R.Matches` reduces to the two equations at these pairs. The equation at
\(\kappa=1\) is \(S^0_t=v_tS_t/2\). At \(\kappa\neq1\) the torus evaluation turns
the equation into \(b_Eh_E(z)/2=v_t(\sum_a\epsilon_z(a)O_{t,a})/2\). These are the
two conditions of `B.TraceMatching`. Conversely, every class of an active triple
has this form, since the triples with classes are exactly those in the image of
the transfer index.

## The regular term

`traceWeights` defines the Labesse–Langlands weights. At the geometric class of a
nonsplit trace \(t\) the weight of \(a\) is \(v_tO_{t,a}\). It is \(0\) at other
classes (`traceWeights_cl`, `traceWeights_relabel`). The weights are summable
because the orbital statement gives finite support of the orbital family. The torus
terms `torusWeights` are \(b_Eh_E(z)\). Under matching, the torus equation of
`B.TraceMatching` is exactly the character-sum condition of the Labesse–Langlands
identity. The orbital statement identifies the rational masses as \(v_t\)
times the sum of the diagonal values. The identity expresses their sum as
half the sum of the stable masses \(v_tS_t\) plus the torus sums with
coefficient \(\iota=1/4\).

The normalization comparison identifies the general regular elliptic term with
`N.elliptic f V`.

## The stable terms

For every transfer index `coefficients_of` gives \(\tau(H)=1\) for the
endoscopic group of the identity triple and \(\tau(H)=2\) for the norm-one
torus of the triple of \(E\). Under
matching the stable term at the identity triple is therefore \(\sum_t v_tS_t/2\).
The sum is finite because only finitely many traces carry nonzero orbital
integrals. The stable term at the triple of \(E\) is
\(2\cdot\sum_z b_Eh_E(z)/2=b_E\sum_zh_E(z)\).
The torus terms have finite support because matching expresses them through the
finitely many traces with nonzero orbital integrals. Each trace has two torus
points (`TraceIndex.card`).

The endoscopic sum runs over the section. Its support lies in the image of the
transfer index, since a triple without classes has stable term \(0\). Reindexing
along the transfer index, an embedding of an option type, leaves two kinds of
terms. The Kottwitz coefficient is \(1\) at the identity triple and
\(\iota=1/4\) at the triple of \(E\), both by `coefficients_of`. This yields
\(\frac12\sum_tv_tS_t+\sum_E\frac14b_E\sum_zh_E(z)\), the expansion of the regular
term.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*, §5, (5.7)–(5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*, §§9.2–9.7, (9.3.1)
  and (9.6.4).
