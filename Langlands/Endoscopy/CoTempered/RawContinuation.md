# Continuing the restriction of the raw integral

`MainDiagram.RawContinuationStatement` connects the convergent integrals
of `RawIntegral` to `Fiber.RawComparison` in `DiagramSpecialization`.
It isolates the continuation used in Step 3 of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Theorem 6.5.1
(pp. 115–116).

Fix a reflection and a Haar measure on the maximal radical $N$. Assume
that this measure pushes forward to the two quotient measures via the
quotient map on $N$ and via representatives $u_0(n)$ in the finer radical
with $u_0(n)n^{-1}$ in the inner radical. The fine Levi is closed. The
ambient topological hypotheses are those of `RawIntegralStatement`.

Use the columns at each $s$ with inclusions $i_s:I_s\to P_{0,s}$ and
$i'_s:I'_s\to P'_{0,s}$. The pair `Raw` consists of $J_s:I_s\to I'_s$
and $J_{0,s}:P_{0,s}\to P'_{0,s}$. On some punctured neighborhood of a
point $z$ in the complex plane, `Convergent` supplies models for both
integrals with the same lift, two inducing representations and an embedding
as in `Reflection.Inclusions`. Its four equivalences identify the source
and target spaces with the corresponding section models. They transport
the two inclusions and give the integral formula separately for each raw
operator. This region may be far from zero.

In the `Charts.source` and `Charts.bottom` coordinates, `RawRegular`
requires meromorphy on the plane for each algebraic dual coefficient of
$J_{0,s}i_s$ and $i'_sJ_s$. A single punctured neighborhood of zero must
work for continuity of all these coefficients. This order of quantifiers
allows an operator identity there after scalar continuation.

Finally, near zero off the origin, `Multiplied` requires $M_s=a(s)J_s$
and $B_s=b(s)J_{0,s}$ for the maximal and bottom maps. The conclusion
is `RawComparison` on a punctured neighborhood of zero, including the
restriction identity for the raw maps. No multiplier is evaluated at zero.
