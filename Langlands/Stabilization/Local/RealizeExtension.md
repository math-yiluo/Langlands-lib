# Realizing a finite local extension in a global splitting field

`Langlands.Stabilization.Local.RealizeExtension.Statement` concerns a
number field \(F\), its algebraic closure \(\Omega\), a finite place \(v\)
and a finite Galois subextension \(E/F\) in \(\Omega\). Write \(F_v\) for
`FiniteCompletion F v`. Let \(S/F_v\) be a finite extension.

There is a finite Galois extension \(E'/F\) in \(\Omega\) containing \(E\)
such that for every place \(w\) of \(E'\) above \(v\) there is an
\(F_v\)-algebra embedding
\[
S \longrightarrow E'_w .
\]
The map on the base is the canonical map of completions for \(w\mid v\).
The embeddings for the various \(w\) can be chosen separately.

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1249, choose \(E'\) to split a torus \(T\) and to contain
a prescribed local Galois extension \(E_0\) in one completion. Here one
takes \(E\) to be a finite Galois splitting field for \(T\) and uses the
identification \(F_0\simeq F_v\) to view \(E_0\) as \(S\). The statement
isolates the field construction for finite \(v\). Adjoining all roots of
a rational polynomial defining a local normal closure allows arbitrary
finite \(S\) and gives the conclusion for every \(w\). Obtaining a
unique place above a new base place is a separate step using a
decomposition field, as in `DecompositionBase.Statement`.
