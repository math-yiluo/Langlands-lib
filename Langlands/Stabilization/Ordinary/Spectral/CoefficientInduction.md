# Induction for the discrete coefficient expansions

Arthur, *A stable trace formula I*, §5, pp. 76–79, (5.6)–(5.8), and §7,
pp. 97–102, (7.9)–(7.12) and Lemma 7.3, use spectral transfer and support on
proper endoscopic groups. This module derives the kernel conditions for the
expansions from comparisons of **individual** characters. It also uses the
cancellation on unstable tests in *A stable trace formula III*, §9, pp. 129
and 132, on each quasisplit site.

`Characters` supplies ordinary and quasisplit endoscopic character families,
with no coefficient fields. At a quasisplit site `Compatible.inverse` only
requires that vanishing of the endoscopic coordinates imply vanishing on the
ordinary support. The opposite implication `forward` starts with vanishing of
all the enlarged ordinary coordinates. The proper transfer conditions require
that the respective common kernels map to tests invisible to stable characters
at the translated radius and labels above the source label. They use the
representative of the transfer of the projected test. These conditions would
follow from the corresponding character identities. The argument does not
require equality of the two kernels.

`Lower.proper_kernel` uses the lower support assertion to restrict each
auxiliary expansion to stable indices. Every such term vanishes. The sum over
labels in the fibre of the parameter map therefore vanishes by uniqueness of
`HasSum`, and the finite weighted sum over active proper classes is zero.
`Lower.factors` subtracts this from the ordinary expansion and uses `inverse`.
`Lower.endoscopic_kernel` treats nonquasisplit groups by proper transfer and
quasisplit groups by (7.11). These implications do not need `forward`.

`Compared.induction` inducts on `Diagram.rank`. Each proper link has strictly
smaller rank and its shifted radius is nonnegative. The lower conclusion gives
factorization at the present group, after which (9.2) and separation on the
chosen geometric levels give support at that group. The proof never uses
support at the current rank to obtain its expansion. The comparisons,
separation, radius compatibility and the spectral families and transfer
conditions themselves remain hypotheses. This is an implication between the
induction inputs and conclusions, without an identification of the families
with the adelic bases in [I].
