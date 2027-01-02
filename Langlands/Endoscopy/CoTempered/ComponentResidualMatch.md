# The value of the gamma quotient on a component standard row

`ComponentResidualMatchStatement` isolates the infinitesimal comparison in the setting of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), Corollary 6.5.2 and §7. It adapts `StarInfinitesimalStatement` to the inducing realization before a summand is selected and uses `ComponentDualityStatement` for the two residual dualities.

Let $Q$ be a compatible inducing realization on a component standard row. Assume a cuspidal trace on the common field for the chosen duality and segment representatives. This trace is invariant under duality, reads tempered packets on the norm diagonal, and adds the paired multisegment contribution under passage to a quotient. Assume that the inducing key is tempered or has an Aubert row assigned to the same duality.

The two residual parameters are conjugate self-dual, and their infinitesimal parameters are simultaneously intertwined. Moreover, for every complex number $z$, the gamma quotient extends at zero with value $z$ if and only if

$$
z=(-1)^{\operatorname{artinOrder}(N)-\operatorname{artinOrder}(D)}.
$$

Here $N$ and $D$ are `Q.I.F.numerator` and `Q.I.F.denominator`, the tensor parameters with the conjugated general linear block. The extension is that of the quotient as a germ. The comparison of the sign with the component characters remains a separate step in (⋆).
