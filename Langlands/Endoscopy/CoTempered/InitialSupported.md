# Exponent zero on the families supporting a class

`InitialSupportedStatement` concerns the induction operator $I$ used on a
Jacquet table, a class $b$ and the actual table operator $F$ at $(b,1)$.
For an occurrence $s$, use the [spectrum of its family](InitialFamilyLines.md)
with the same parity of standard degree. Assume separation by the parameter
and generator values in each such spectrum.

`InitialFamilyAt` consists of `InitialUnitaryStep` in this family, including
the structure formula with coefficient two, and equality of that induction
operator with $I$ on the tempered members of the family. The equality only
concerns those basis vectors. The family data are required at $s$ if its
parameter contains $(b,1)$ or if $I[s]$ is nonzero. For a discrete member $t$
in the sense of `InitialDiscrete`, with $b$ absent and $I[t]$ nonzero, assume
also the [two-block packet comparison](InitialIsolated.md) for a choice of
these data at $t$.

The conclusion `InitialSupported` on the whole table gives the following
properties.

* Induction by $I$ adds two copies of $(b,1)$, restricts to the old
  character and has multiplicities at most one (`SinglePair`).
* The highest derivative at zero satisfies [`InitialZero`](InitialReduction.md).
* A member whose parameter contains two copies of $(b,1)$ occurs in
  induction from some tempered member.
* For a discrete $t$ lacking $b$ and a tempered member $\sigma$ occurring in
  $I[t]$, the decomposition `InitialIsolatedSplit` holds and
  $F[\sigma]=[t]$.

Thus the splitting is asserted only where there is an occurrence. The
restriction and multiplicity claims are vacuous when $I[s]=0$. The
statement leaves the verification of the one-step data and packet
comparison for a given group separate.

This is a derived step in the calculation of the character in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 7.2.2(2), p. 123 and §7.3, following the argument in
Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, proof of
Proposition 5.4, p. 398. The restriction to the family of each contributing
member allows the calculation to use separation on that family alone.
