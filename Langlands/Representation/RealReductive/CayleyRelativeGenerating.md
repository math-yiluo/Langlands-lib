# Generating a component sum from a relative family

Let $S$ be a parabolic pair in a real reductive group $G$, $F$ a relative
coroot family of length $m$ for $S$, and $P$ a coroot coarsening. Thus
$P$ has split part equal to the common kernel of the selected roots on the
split part of $S$. Write $M$ for the zero Levi of $P$.

`RelativeCorootFamily.IsSingleFlip i g` means that $\operatorname{Ad}(g)$
fixes the common kernel of the real parts of the roots on the **whole**
initial Cartan, negates the compact direction of triple $i$ and fixes the
other selected compact directions. For $g\in M$ this is equivalent to
`CorootFamily.IsSingleFlip` on `innerFamily` with ambient group $M$.
Indeed the directions are unchanged and the inner forms are restrictions.
Project an element of the original kernel to the inner Cartan by subtracting
its split projection for $P$. The difference lies in the kernel because all
selected roots vanish on this split part. The subtracted vector is fixed by
$g$, so fixing the inner kernel also fixes the original one.

## Decomposition criterion

Assume `R.IsConnectedRealPoints`, an irreducible discrete series $\sigma$
of the zero Levi of $S$, and a purely imaginary induction exponent $\nu$.
Suppose $m=n+1$, the compact vector of $F$ is a series vector for $\sigma$,
and each selected coroot sign acts on some nonzero vector of $\sigma$ by
its relative parity sign. Assume $\nu$ vanishes on the selected coroots
and no element of $G$ gives a single flip at any index. Let $d$ be the
complex finrank of the commutant of the normalized induction and let
$c=[M:M^\circ]$. If the Levi of $P$ is all of $G$ or
$(d-1)c < 2^m$ (natural arithmetic), then
`hasCayleyDecomposition_of_coarsening` proves `S.HasCayleyDecomposition σ ν`.
No connectedness of $M$ is assumed.

The proof uses `CayleySeriesSummand` to find one discrete series constituent
of the component coefficient retaining the series vector. The coroot signs
in the component coefficient map to the original ones. Each original sign is
central, hence by unitarity and irreducibility the eigenvalue is its scalar
on the entire space. Apply the isometric embedding of the constituent to
any nonzero vector to recover this scalar on the constituent. The parity
and vector identities of `CayleyRelativeFamily` give `SupportsSeries` for
the inner family. The comparison of single flips supplies the reflection
exclusion, yielding `HasGeneratingCorootFamily`. Vanishing on the coroots
makes the inner parameter zero by `CayleyCorootCoarsening`. The conclusion
now follows from `CayleyGeneratingFamily`.
