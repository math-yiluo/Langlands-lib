# Proof of the local weighted mass calculation

`Langlands.Ngo.Counting.localMass` proves [`LocalMassStatement`](LocalMass.md). It implements the point and measure calculation of Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS 111 (2010), proof of Proposition 8.2.5, pp. 144–146. The geometric point descriptions, Lang equations, finiteness of rational classes and of the skeleton, and agreement of character values enter as hypotheses.

## From rational classes to twists

Apply [`rationalComparison`](RationalComparisonProof.md) to the chosen representatives in the orbital family. This gives Frobenius transporters `g c` and stabilizer elements `j c = (g c)⁻¹ σ(g c)`. By [`twistPartition`](TwistPartitionProof.md), for each twisted object there is a unique class `c` such that its twist is Frobenius-conjugate to `φ (j c)`. The map used here is `D` followed by forgetting the integral condition. This argument allows a class to have no objects.

## A common measure for the models

Fix a class `c`. Its two endpoints correspond under `f`, so `E` identifies their stabilizers. The inverse translate of the first endpoint by a rational element is again fixed by `Γ`. Equivariance on fixed points and the test comparison therefore give the equivalence of the two integral conditions needed by [`modelTransport`](ModelTransportProof.md). Use that theorem in the reverse direction to reduce the model assertion to the Frobenius presentation.

Normalization supplies a topological isomorphism `d` from the common stabilizer `T` to the first endpoint stabilizer and a compatible quotient measure. Restrict `E` to an isomorphism `k` between the two endpoint stabilizers. The second stabilizer is closed by continuity of the inverse of `E`. The composite of `d` and `k` has the required conjugation formula by hypothesis. Apply `isCompatible_map_equiv` and use \(k_*(d_*dt)=(k\circ d)_*dt\) to get compatibility for the composite. The helper `changeMeasure` replaces equal measures in this property. Now [`integralModel`](IntegralModelProof.md) gives the model with common kernel volume `dt.real N`.

## Weighted sum

Apply [`orbitalMass`](OrbitalMassProof.md) with the partition and these models. This gives finiteness of the twisted groupoid, including its automorphism groups. For each `c`, specialize the character comparison to `A.repr c`, `g c` and `j c`. Thus the weight on the locally constant invariant of `A.repr c` is \(\chi(\varphi(j_c))\). With \(I_c\) the orbital integral of the unit test for the quotient measure `A.measure c`, the resulting mass is
\[
  \operatorname{vol}_{dt}(N)\sum_c \chi(\varphi(j_c)) I_c
  = \operatorname{vol}_{dt}(N)\,O^{\mathrm{weight}}(1_U).
\]
Here \(O^{\mathrm{weight}}\) is `kappaOrbitalIntegral` in the original rational presentation of §1.7, p. 16. The factor comes from the kernel on `T`, corresponding to \(J'_a(\mathcal O_v)\) in the formula on p. 146.
