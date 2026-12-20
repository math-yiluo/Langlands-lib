# Detecting the packet table operator on averaged connected tests

`Langlands.Endoscopy.Tempered.tableOperatorDetection` proves
[`TableOperatorDetectionStatement`](TableOperatorDetectionStatement.md).
Fix a presentation $p$ and a word $z$, and write $D$ for `R.value p z`.
Let $H$ be the open identity component of the ambient row, $\nu$ its
restricted Haar measure, $E$ extension by zero, and $N$ the ambient
`ECR.Kind.index`. For a test $f$ on $H$ put
$f^{\mathrm{av}}=(f+f\circ c^{-1})/2$. The two identities are

$$
D(E f^{\mathrm{av}})=D(E f)
 = N^{-1}\sum_d \operatorname{tr}\bigl(Y_d(f\,d\nu)\,(m_d T_d)\bigr),
\qquad m_d=\texttt{S.count}\ d.
$$

## Restricting and averaging each occurrence

For a residual occurrence $b$, let $\pi_b$ be its full induction and $A_b$
its paired self-intertwiner. In `restrictOne`, `cosetRestriction` at the unit
coset replaces the full trace at $Ef$ by the restricted trace
$\tau_b(f)=\operatorname{tr}((\pi_b|_H)(f\,d\nu) A_b)$, since
$A_b\pi_b(1)=A_b$. Thus $D(E f)=N^{-1}\sum_b\tau_b(f)$. Each occurrence
contributes even when several occurrences have the same support class.

In `averagedTrace`, `twistedDistributionEquiv` identifies
$\tau_b(f\circ c^{-1})$ with the trace at $f$ for $(\pi_b|_H)\circ c$,
using $c_*\nu=\nu$. The relation $h\epsilon=\epsilon c(h)$ gives

$$
\pi_b(\epsilon)\pi_b(c(h))=\pi_b(h)\pi_b(\epsilon).
$$

The same equivalence $\pi_b(\epsilon)$ commutes with $A_b$ by equivariance
on the full group. Hence `twistedDistribution_eq_of_equivariant` gives
$\tau_b(f\circ c^{-1})=\tau_b(f)$. Linearity removes the average. This step
uses neither an involution hypothesis on $c$ nor an action of $\epsilon$
on the individual blocks.

## Collecting the blocks

Write $i_{bk}$ and $q_{bk}$ for the inclusions and projections of the
resolution. Using $\sum_k i_{bk}q_{bk}=1$, `collectBlocks` applies
`twistedDistribution_eq_sum_diagonal` to express $\tau_b(f)$ as a sum
of traces on the block representations with twists $q_{bk}A_b i_{bk}$.
For tag `none` the twist vanishes, so the trace vanishes by homogeneity.
For tag `some d` the specified equivalence conjugates this twist to $T_d$.
Then `twistedDistribution_eq_of_equivalent` gives the trace for $Y_d$ with
operator $T_d$. Interchanging the finite sums counts the pairs $(b,k)$
with each tag. `twistedDistribution_smul` absorbs this count $m_d$, cast
to $\mathbb C$, into $T_d$. This proves the second identity.

## Finding a nonzero value

Assume the finite irreducible splittings and the Whittaker hypotheses.
The witness for tag $d_0$ contributes one to the inner count for its
occurrence, so `detectBlocks` obtains $m_{d_0}>0$. For any vector $v$,
surjectivity of $T_{d_0}$ gives a preimage of $m_{d_0}^{-1}v$, which is
a preimage of $v$ under $m_{d_0}T_{d_0}$. This is the only surjectivity
needed by [`operatorNonvanishing`](OperatorNonvanishingProof.md) for the
weighted family. The Whittaker space is a line at $d_0$ and vanishes
elsewhere, so that theorem supplies $f$ with nonzero weighted sum. Its
argument allows any nonzero eigenvalue on the line.

The ambient index is two for `.evenO` and one in the other cases.
Multiplication by $N^{-1}$ therefore preserves nonvanishing, and the
first identity gives $D(E f^{\mathrm{av}})\ne 0$ for this same $f$.
