# Connecting map for a central quotient

For the central exact sequence $1\to A\xrightarrow{i}G\xrightarrow{q}Q\to 1$
of `CentralDefect` with $\Gamma$ a topological group, `boundary` is the
connecting map
$$
H^1(\Gamma,Q)\longrightarrow H^2(\Gamma,A)
$$
in the lower row after (3.18) of T. Kaletha, *Global rigid inner forms*
(2018), §3.6. It sends a class to the class of the defect of a
normalized locally constant lift.

Twisted conjugation of the lift $b$ by $g\in G$ preserves its defect
$c$ since $i(c)$ is central. Multiplying $b$ on the left by $i(k)$ for
a central cochain $k$ gives defect $d$ exactly when
$$
d(\sigma,\tau)k(\sigma\tau)=k(\sigma){}^\sigma k(\tau)c(\sigma,\tau).
$$
For two lifts of the same class, lift the comparing element of $Q$ to
$g$. After twisted conjugation their ratio lies in the kernel. It is
locally constant by smoothness of the action and comes from a locally
constant $k$. This proves independence of the defect class. Conversely,
for any representative $d$ of the boundary class, the cochain witnessing
the displayed equation adjusts the lift to have precisely this defect
(`boundary_eq_iff`).

Taking $d=1$ shows that the boundary vanishes exactly on the image of
$H^1(\Gamma,G)$, since the adjusted lift is then a cocycle. When $G$ is
abelian, `mem_range_boundary_iff` also gives exactness at $H^2(\Gamma,A)$.
Indeed $[c]$ maps to the identity in $H^2(\Gamma,G)$ precisely if $i(c)$
is the defect of a locally constant $G$-valued cochain. Such a cochain
projects to a $Q$-cocycle, and its class has boundary $[c]$.
