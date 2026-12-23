# Twisted traces on the auxiliary central quotient

`CompactTransfer.CentralTraceStatement` relates the twisted trace of an
ordinary test to the trace of its central average. This is a derived
step for the auxiliary spaces of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, IV.2.1 and IV.3.4, pp. 441–443
and 462.

Fix a linear real reductive group \(G\), a topological twisted space
\(X\) with base point \(\delta\), a closed central subgroup \(C\) and a
continuous character \(\chi\) of \(C\). Use Haar measures \(dg,dc\), with
\(dc\) also right invariant, and the Borel structures on \(G,C,C\backslash G\).
The statement provides a compatible measure on \(C\backslash G\) and
applies to every such measure \(\nu\).

For an \(\omega\)-representation, write \(\pi\) for its ordinary action
and \(B_\delta\) for its operator at \(\delta\). The condition
`OmegaRepresentation.CentralAction` says that \(\pi(c)=\chi(c)I\) for
\(c\in C\). `OmegaRepresentation.HasCentralTrace` asks for a trace class
operator \(T\) of the indicated trace for which, for each pair \(x,y\) of
vectors, the function
\[
 g\longmapsto F(g\delta)\langle y,\pi(g)B_\delta x\rangle
\]
descends to a \(\nu\)-integrable function on \(C\backslash G\) with
integral \(\langle y,Tx\rangle\).

Suppose the central action condition holds. For a smooth compactly
supported test \(f\) and an auxiliary test \(F\) in `Tests.central` with
\(F(t)=\int_C\chi(c)f(ct)\,dc\), the ordinary twisted trace relation for
\(f\) and the quotient trace relation for \(F\) hold for exactly the same
scalars. This comparison does not assert trace class for an arbitrary
representation. Also, if \(F\) belongs to a sum of left compact types
indexed by \(\Omega\) and has nonzero quotient trace, some type in
\(\Omega\) occurs in the ordinary representation restricted to the
maximal compact subgroup. Here the lift preserving types from
`CentralTests` lets one use the occurrence criterion for ordinary tests.
