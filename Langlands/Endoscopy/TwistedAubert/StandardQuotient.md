# The sign on a multiplicity-one quotient

This is the trace comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), proof of
Proposition 4.1.3, p. 81. Its intended application takes the middle
complex to be the twisted Aubert complex of the standard module,
the first complex to come from its tempered subrepresentation, and the
third from the cokernel.

`SingleQuotient` records an exact sequence
$0\to K\to I\to\pi\to 0$ and operators on the three terms compatible
with the arrows. It requires that $K$ have no subquotient isomorphic to
$\pi$. In `SingleQuotient.trace`, $\pi$ is irreducible, its operator is a
linear equivalence $A$, and the three representations are admissible.
The other inputs include a degreewise short exact sequence of trace
diagrams $X\to Y\to Z$ with terminal resolutions in a common degree
$m$ onto admissible $\pi,\delta,\tau$ respectively. The arrows commute
with the operators at degree $m$, and $\pi$ is absent from $\tau$.

`ChainMap.natural` applies naturality of the signed terminal action to
the induced maps. By exactness on the terminal quotients and additivity of
the twisted distribution, `ChainMap.Exact.alternating` gives
$E_Y=E_X+E_Z$ for the alternating traces through degree $m$. The hypothesis
on the standard module is $E_Y=\beta\,\mathrm{tr}_I(\cdot,T_I)$,
corresponding to Lemma 4.1.4. Additivity also splits the right hand trace
into the traces on $K$ and $\pi$. For any test $f$, `isolate_trace`
produces a test with the same values on $\pi$ for both terminal and
quotient operators and zero values on $K,\tau$. Thus
$E_X(f)=\beta\,\mathrm{tr}_{\pi}(f,A)$.

`SingleQuotient.detects` additionally assumes that the degree-$m$ action
on $X$ and $A$ twist by the same continuous involution. The operator
comparison `Resolves.signedOp_eq_of_trace` then identifies the signed
terminal operator with $\beta A$. Lifting any nonzero vector of $\pi$
and cancelling the Euler sign gives the `Detects` witness, with factor
$(-1)^m\beta$ on the unsigned terminal map. The result leaves the
standard-module identity, the two exclusions and the representation and
complex data as hypotheses.
