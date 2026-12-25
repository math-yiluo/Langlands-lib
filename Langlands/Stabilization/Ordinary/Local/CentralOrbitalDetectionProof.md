# Proof of the central perturbation criterion

`Langlands.Stabilization.Ordinary.Local.centralOrbitalDetection` proves
`Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetectionStatement`
(module `Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetection`).
It uses only the definitions of `Langlands.Endoscopy.Global.LocalOrbital`
and the hypotheses of the statement, through five private lemmas.

## Translation of classical and stable integrals

`shift_classical`: let \(z\) commute with every point and
\(b=z\,x^{-1}ax\). Coherence of the measures (`Measures.Coherent`) gives a
measure-preserving equivalence of the quotients over \(a\) and \(b\) sending
\([y]\) to \([x^{-1}y]\). Changing variables along it identifies the
classical orbital integral of \(f\) at \(b\), the integral before the
discriminant factor, with `shiftedIntegral` of \(f\) at \(a\) and \(z\).
For \(z=x=1\) this says that the classical integral at \(a\) is the
translated integral at \(z=1\).

`shift_geometric`: if the image of \(z\) under base change to the algebraic
closure commutes with every point there, then \(zx\) and \(zy\) are
geometrically conjugate exactly when \(x\) and \(y\) are; the multiplier
passes through the conjugation and cancels.

`shift_stable`: let \(z\) satisfy both commutation conditions, let
\(b=za\), and let \(S\), \(T\) be families of rational orbit
representatives (`Representatives`) for \(a\) and \(b\). For \(r\in S\),
the translate \(zr\) is geometrically conjugate to \(b\) by
`shift_geometric`, so the covering property of \(T\) gives \(t(r)\in T\)
and \(x_r\) with \(x_r^{-1}t(r)x_r=zr\). The map \(r\mapsto t(r)\) is
injective by the uniqueness property of \(S\) and surjective by applying the
covering property of \(S\) to \(z^{-1}u\) for \(u\in T\), with uniqueness in
\(T\). Reindexing along it and applying `shift_classical` term by term gives
\[
 \sum_{t\in T}I_{\mathrm{cl}}(t,f)=\sum_{r\in S}\mathrm{shiftedIntegral}(r,f,z).
\]
For \(z=1\) and \(S=T\) this writes the stable classical sum at \(a\) as a
finite sum of translated integrals at \(z=1\).

## Detection

`detects_of_open` reduces `Detects` for a family of tests whose index
filter is `classFilter p c` to the following: for every test \(f\) and
open \(W\) in \(Y\), if the orbital value of \(f\) vanishes at every index
\(j\) with \(p(j)\in W\) and \(j\in R\), then it vanishes at every \(j\)
with \(p(j)\in W\). The reduction lifts an element of the orbital quotient
to a test (surjectivity of `Submodule.mkQ`) and replaces a neighborhood of
\(c\) by an open subneighborhood.

For the invariant tests, let \(p(a)\in W\) and suppose the normalized
integral at \(a\) is nonzero. Then the classical integral at \(a\), which
is the translated integral at \(z=1\), is nonzero, and by `ShiftContinuous`
the translated integral stays nonzero for \(z\) in a neighborhood \(U\) of
\(1\). `CentralApproach`, applied with \(U\) and the neighborhood \(W\) of
\(p(a)\), gives \(z\in U\) and \(b=za\in R\) with \(p(b)\in W\). The
hypothesis makes the normalized integral at \(b\) vanish. It equals the
weight at \(b\) times the classical integral at \(b\), which by
`shift_classical` is the translated integral at \(z\). The weight is
positive (`LocalTestData.weight_pos`), so the translated integral at \(z\)
vanishes, a contradiction.

For the stable tests with a family \(T\) of representatives the argument is
the same, with the classical integral replaced by the finite sum over
\(T(a)\), whose translates are continuous at \(1\) as a finite sum of
continuous functions, and with `shift_stable` comparing the sum over
\(T(b)\) with the translated sum over \(T(a)\).

## The finite places

`finite_shift`: at a finite place each test is locally constant on each
component, and its support is contained in the central translates of a
compact set \(K\). Joint continuity of multiplication and compactness give
a neighborhood of \(1\) on which \(f(zy)=f(y)\) for all \(y\in K\). If
\(f(y)\ne0\), write \(\mathrm{embed}(a)\,y\in K\); centrality and the
equivariance `LocalTestData.eval_central` multiply both sides by the same
nonzero value of \(\chi(a)^{-1}\), which cancels, so \(f(zy)=f(y)\). If
\(f(zy)\ne0\), the same argument with \(z^{-1}\), which is in the
neighborhood for \(z\) near \(1\), gives \(f(y)=f(zy)\). If both vanish
the equality is trivial. This is the first part of the finite-place
assertion. For \(z\) in this neighborhood the integrand of
`shiftedIntegral` agrees with the one at \(z=1\) at every point of the
quotient, so the translated integral is constant near \(1\), giving
`ShiftContinuous`.
