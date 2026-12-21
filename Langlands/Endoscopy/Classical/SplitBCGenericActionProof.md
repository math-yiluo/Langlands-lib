# Generic action for split p-adic symplectic and odd special orthogonal groups

`Langlands.Endoscopy.SplitBC.genericAction` proves
[`SplitBC.GenericActionStatement`](SplitBCGenericActionStatement.md) for split
$\mathrm{Sp}_{2n}(F)$ and $\mathrm{SO}_{2n+1}(F)$ over a p-adic field $F$.
Its final conclusion, `FixesGeneric`, says that the self-map
`w.selfMap (π a) (R a) (A a)` fixes every vector in each generic summand of the
given splittings. For a unique generic constituent this gives the scalar $1$
assumed just before Theorem D.2.1 of AGIKMS.

## Proof

The proof applies [`SplitBC.genericActionReduction`](SplitBCGenericActionReductionProof.md)
to [`Tempered.classicalGenericAction`](../Tempered/ClassicalGenericActionProof.md).
The reduction takes a proof of `Tempered.ClassicalGenericActionStatement` and
returns the split comparison at the same twenty universe levels. It specializes
the induced model to `standardParabolic`, uses `jacquetCell` and the pinned
character `whittaker fam rank ψW.complex`, and supplies the open-cell hypotheses
and the smoothness of the inflated translated representation.

The general theorem uses the Levi sum identity and the residual and cycle
hypotheses to deduce $\omega\circ A_a=\omega$ for every Levi Whittaker functional.
For an induction admitting a nonzero Whittaker functional, the comparison still
assumes multiplicity one on both inductions, the specified Jacquet values and
the Whittaker equation $\Omega_w\circ R_a=\Omega$. The open-cell comparison
gives $\Omega\circ P.\mathrm{map}(A_a)=\Omega_w$, so the composite preserves
$\Omega$. The general theorem turns this into `FixesGeneric`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 181–182
(the generic-action assumption in §D.2) and p. 27 (the ordinary case of
Theorem 1.8.1(1) for the Whittaker equation).
