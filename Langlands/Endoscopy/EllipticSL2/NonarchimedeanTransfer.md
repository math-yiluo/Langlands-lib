# Residue-normalized transfer for the elliptic torus of SL₂

Let $F$ be a nonarchimedean local field of characteristic zero, $d$ a
nonsquare in $F$, and $T$ the norm-one torus of $F(\eta)$ with $\eta^2=d$.
Given Haar measures $\mu$ and $dt$ on $\mathrm{SL}_2(F)$ and $T$, a scalar
$L\in\mathbb C$ for the $\lambda$-factor and a pinning parameter $t\in F^\times$,
`nonarchimedeanTransfer d μ dt L t` is a complex linear map from all
Schwartz–Bruhat tests on the group to inversion-invariant Schwartz–Bruhat
functions on $T$. The normalization follows [the elliptic factors](Factors.md)
for Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, (2.5.1).

For $z=a+b\eta$ with $b\ne 0$ and any nonnorm $u$, the theorem
`nonarchimedeanTransfer_hilbert` evaluates this function as
$$
 (d,t)_F L (d,b)_F\sqrt{|4db^2|_F}
 \left(\frac{O_\mu(f,\operatorname{embed}(z))}{dt(T)}-
       \frac{O_\mu(f,\operatorname{scaled}(z,u))}{dt(T)}\right).
$$
Here $(d,\cdot)_F$ is the Hilbert symbol, $|\cdot|_F$ sends a uniformizer to
the reciprocal residue cardinality, and $O_\mu$ denotes the full group integral.
`transfers_iff_eq_nonarchimedeanTransfer` characterizes the output uniquely by
the quotient orbital equations for any compatible measures.
`exists_nonarchimedeanTransfer` supplies both a nonnorm and such measures
simultaneously for all inputs. With $L^2=\kappa(-1)$ the genuine lift
satisfies the [root transfer equation](Transfer.md). The auxiliary lift
satisfies its equation under the same character hypotheses as in
[the general smooth transfer](SmoothTransfer.md).

To specialize the latter construction, the proof uses a compatible field
norm for the given topology and derives properness from local compactness.
The continuous residue-normalized absolute value is nonarchimedean and equals
`distribHaarChar` on units by
`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue`.
The [local class theorem](LocalProof.md) provides the norm classes, a nonnorm
exists by the index-two description, and independence permits any other
nonnorm in the evaluation. The two Hilbert symbols follow from that same
local class theorem. The map leaves the scalar $L$ as a parameter.
