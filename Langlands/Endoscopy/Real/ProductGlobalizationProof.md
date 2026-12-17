# Synchronizing two product globalizations

`Langlands.Endoscopy.Real.ProductGlobalization.synchronization` proves
[`SynchronizationStatement`](ProductGlobalization.md). It gives the
conditional Sp/SO parameter step (♭) in AGIKMS, proof of Lemma E.3.1.
The two global parameters specialize to the given $\phi$ at their
respective distinguished places. Every other real component equals a
single standard class $\phi_{\mathrm{gen}}$ with the prescribed central
character. AGIKMS takes this character to be trivial. The argument works
for the character $\chi$ fixed by `Problem.auxiliaryCharacter`.

## Proof

Let $u,t$ be the distinguished places of the totally real fields $K,L$
of degrees $d,d+1$, with $1<d$. By `card_away`, deleting these places
leaves $d-1$ and $d$ real places, respectively. Since $1\le d$, adding
one to the first count recovers the second. These are the exponents of
the common auxiliary scalar in the comparison on p. 199.

Both degrees exceed one, so the two `SingleFieldStatement` hypotheses
give cutoffs $B,C$. Apply `CommonScales` at $\max(B,C)$ to obtain a
single $n$ above or equal to both cutoffs and admissible for both fields.
Separate unbounded sets of admissible scales would not suffice, since
they could be disjoint. Apply each prescription at this same $n$ to
obtain lifts $g,h$. We retain both admissibility proofs and both full
`Prescribed` conclusions, including specialization at $u,t$.

Take $\phi_{\mathrm{gen}}$ from the local existence clause of
`Admissible` for $K$. This gives `Discrete` for the marked weights
`P.scaled n` and the equality $D.\mathrm{centre}(\phi_{\mathrm{gen}})=\chi$.
For any $v$ in `Away u`, `Prescribed.auxiliary` gives discreteness of
$g_v$ at the very same weights and

$$
D.\mathrm{centre}(g_v)=\chi=D.\mathrm{centre}(\phi_{\mathrm{gen}}).
$$

Apply `IdentificationStatement` to obtain $g_v=\phi_{\mathrm{gen}}$.
The auxiliary clause for $h$ gives the same argument at each place in
`Away t`, using the **same witness from $K$**. Both families take values
in the common real image specified by $D$. Equality is equality of
standard sums, with the full orthogonal action allowed in the even
orthogonal case.

## Inputs for actual groups

The application requires a faithful interpretation of the real image,
its marked weights and its centre, including descent of the central
character to the chosen classes. It needs the stated identification
criterion and arbitrarily large common scales compatible with weight
parity, separation, the local character and the two sets of diagonal
central tests including their finite contributions.

In **each** fixed field the single-field hypothesis must supply the
prescription at every sufficiently large admissible scale. This includes
cuspidal realization of the smaller constituents with their indicated
localizations, determinant and endoscopic image conditions, the generic
elliptic product, realization of the central tests, the real group
identifications and the finite-place conditions. In particular, the
diagonal finite parameters use the given reciprocity convention and
allow at most one ramified character occurrence at each finite place.
These inputs must be established independently of the real scalar
identity under study. The global trace comparison and cancellation of
local factors are separate steps. The theorem makes no assertion about
unitary groups over CM extensions.

The source for (♭) and the two exponents is Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, arXiv:2410.13504v3, Appendix E.3, pp. 197–199,
especially p. 198, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
