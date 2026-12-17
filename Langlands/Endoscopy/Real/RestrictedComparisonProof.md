# Restricted comparison for the chosen composite lift

`Langlands.Endoscopy.Real.RestrictedTrace.restrictedComparison` proves
`RestrictedComparisonStatement` for arbitrary `Setting` and `ComparisonData`
under the five hypotheses in [RestrictedTrace](RestrictedTrace.md). It gives
a separating place, characterizes the continuous stable product form and
proves the global character identity on **every** isolating twisted test.
This is the restricted part of the global comparison used on p. 198 in the
proof of AGIKMS Lemma E.3.1, before any place is cancelled.

## The place and the stable form

By `Membership.member`, `square` and `composite`, the chosen lift belongs
to the family, is elliptic and satisfies
`P.seed.card ≠ 1`. Hence `ArchTests.b` supplies a single
place in $V$ excluding all competing simple local data for that lift.
The full archimedean hypotheses are retained. Only clause (b) at the chosen
lift is needed for this conclusion. Finding a test with prescribed nonzero
trace at the separating place is a separate problem.

Write $B$ for `D.stable` and $B_1,B_2$ for the two factor characters.
`StableModel` gives continuity and $B(l\boxtimes r)=B_1(l)B_2(r)$.
Any other continuous linear form with that product law agrees with $B$
on every exterior product. `StableModel.determines` therefore gives
uniqueness on the entire stable test space.

Apply the same determination property to the stable discrete form $S_G$
and the scalar multiple $(w_1w_2)B$. The first is continuous by
`discContinuous` and the second by continuity of multiplication in
$\mathbb C$. On exterior products, `Expansion.product` and the two
`SmallerDegree` formulas give

$$
 S_G(l\boxtimes r)=S_1(l)S_2(r)
  =(w_1B_1(l))(w_2B_2(r))=(w_1w_2)B(l\boxtimes r).
$$

`Membership.smallerLeft` and `smallerRight` justify both applications.
Consequently $S_G=(w_1w_2)B$ even on transfers that need not be pure products.

## Vanishing and comparison

Fix any $f$ satisfying `D.Isolates f`. For each other datum $H$ the proof
splits on `P.shape H.val`.

* For a product, `Membership.productRanks` bounds both factor degrees
  strictly below $N$. Then `SmallerDegree.vanishing` makes $S_H$ zero.
* For each simple shape, isolation gives $\tau_H f=0$ and linearity gives
  $S_H(\tau_H f)=0$. Here $\tau_H$ is the supplied Artin transfer.

Every term in `Expansion.stabilized` is therefore zero. Uniqueness of the
sum (`HasSum.unique` with `hasSum_zero`) gives
$I(f)-\iota_G S_G(\tau_G f)=0$ without any finiteness assumption on the
index set. Writing $T$ for the twisted trace with `D.rep.W.op` and $c$
for `D.spectralWeight`, the spectral and weight identities now yield

$$
 cT(f)=I(f)=\iota_G S_G(\tau_G f)
   =\iota_G(w_1w_2)B(\tau_G f)=cB(\tau_G f).
$$

`Expansion.nonzero` allows cancellation of $c$. This global coefficient
is distinct in meaning from the unknown local proportionality scalar
$c(\phi)$ in Lemma E.3.1. No local value is divided out.

## Application to real groups

An application must supply the globalization, identify its lifts, local
fibres and component maps, and verify `Membership` and the full family of
`ArchTests`. It must realize the test spaces, stable characters, normalized
Whittaker trace and geometric transfers with compatible measures. It must
also justify the continuity and determination properties, the stabilized
and spectral expansions with their coefficients, and the smaller-degree
multiplicity and vanishing inputs independently of the degree-$N$ real
character identity and the final classification. Neither enters this proof.

Passage to arbitrary pure tuples still requires normalized tensor evaluations,
a separating test and real cross relations as in `ProductExtractionStatement`.
The finite-place comparisons, nonvanishing and the two globalizations with
common auxiliary parameter used to determine $c(\phi)$ remain separate.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix E.2–E.3, pp. 197–199, especially Lemma E.3.1
and Remark E.3.2 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
