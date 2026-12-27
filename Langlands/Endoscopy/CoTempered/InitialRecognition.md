# Jacquet constituents at exponent zero

`InitialRecognitionStatement` supplies the recognition hypothesis of
[the cuspidal line criterion](InitialTableLine.md) and determines the
residual parameter. This is a derived result for the initial case of
AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §7.3. The stable character and commutation diagram
in §C.3, printed pp. 169–170, motivate the transfer hypothesis. The
calculation here treats exponent zero separately from the subsequent
positive-exponent calculation in §C.3.

Fix a table, a tower, a label $b$ and the packet operators $F$ and $A$
for the Jacquet derivative and induction on this line at exponent zero.
Write $m_y$ for the multiplicity of $(b,1)$ in the labeled parameter
$\phi_y$ and $V_y$ (`vec`) for the sum of the ambient codes at the key
of a tempered good-parity occurrence $y$, counted with multiplicity.
Assume $FAv=AFv+2v$ for all vectors of natural multiplicities. For
every eligible $y$ with $m_y\ge 2$, assume an `Addition` from a smaller
packet $x$ to $y$, including the weighted packet induction identity.

For every eligible $x$ with $m_x\le 1$ assume `Transfer`. The cuspidal
labels have a fixed injective unitary realization over the given
$p$-adic field with continuous involution. The tested representation
has positive rank, is admissible and irreducible, and realizes the last
endpoint of the singleton segment of $b$. Its conjugate dual realizes
the base. The GL representation is a simple Langlands head for centered
segments with the labels and lengths of $\phi_x$. It has a twisted
extension. On a complex subspace containing the packet sum and invariant
under the complexification of $F$, an injective linear map takes the
sum to the twisted GL character and intertwines the derivatives for
the given Haar measures.

For each eligible $y$, every irreducible code in $F[y]$ is the code of
a tempered good-parity occurrence $x$ with
$\phi_y=\phi_x+2[(b,1)]$. For every `Addition` from $x$ to an eligible
$y$ the packet sum satisfies

$$
 F V_y=2\lfloor m_y/2\rfloor V_x.
$$
