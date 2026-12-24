# Supplementary characters and the constant term

Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 156–158, regroups (3.5.6) by elliptic triples on Levi subgroups.
The weights $\gamma_G(\tau)$ account for the different placements of a
Levi. On pp. 163–164 the argument for (3.5.12) uses the absence of
trivial triples from the supplementary expression. `LiftedDescentStatement`
gives a sufficient condition to identify a supplementary character with
a scalar multiple of a single nontrivial occurrence in this regrouping.

Let $T$ be a lifted trace, $f$ a map on compatible local families taking
values in its test space, and $R$ a system of rows with a marking of the
trivial occurrences. `Rows.Placed` requires the following data.

* The marked rows agree with a standard character presentation after
  elliptic descent. Choose a standard module, an essential lift $r$ and
  one placement $e$ of that lift.
* The lifted action of $T$ is transported to the ambient inducing block
  with its chosen representative $s=\mathrm{pick}(r)$. The tests agree
  under pullback up to a constant factor. `LiftedTrace.Pullback` uses the
  Haar normalization of `LiftedTrace.Transport` and allows separate
  scalars on the tests and on the intertwining operators.
* Under homomorphisms to a common group the lift of $T$ and $s$ have
  conjugate images. The kernel on the side of $T$ is its specified
  central subgroup. Triviality of the chosen placement implies $s=1$.
* `Descent.Conjugates` requires a pullback on the Levi groups from each
  placement to $e$, including compatibility of the descended tests on
  local families. The different placements can have different scalars.

Assume the lifted averaging result at both pairs of universes, with its
trace ideal, linearity and cyclicity inputs. If the lift of $T$ lies
outside its specified central subgroup, some unmarked occurrence $j$
and some $c\in\mathbb C$ satisfy $T(f(X))=c\,R.\mathrm{trace}(j,X)$
for all compatible local families $X$. The scalar incorporates the
positive placement weights of `Descent.constantTerm` and can be zero.
The constant-term identity relates the ambient and Levi traces. All
operator equivalences in the hypotheses are between corresponding
ambient groups or between corresponding Levi groups.
