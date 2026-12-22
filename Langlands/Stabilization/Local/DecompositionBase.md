# The base change to the decomposition field

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1249–1250, one chooses a finite Galois extension
\(E'/F\) and a place over the distinguished place \(v_0\), then replaces
\(F\) by the fixed field of the stabilizer of the chosen place.

`Langlands.Stabilization.Local.DecompositionBase.Statement` isolates
this step with \(E\) denoting \(E'\). Let \(w\mid v\) in \(E/F\) and
let \(K\) be its decomposition field. There is a place \(t\mid v\) of
\(K\) under \(w\) satisfying both

* \(K_t\simeq F_v\) as \(F_v\)-algebras,
* \(w\) is the unique prolongation of \(t\) to \(E\).

The second condition expresses full local degree by the sum of local
degrees. The existence of \(w\) above \(t\) is explicit since the Lean
uniqueness condition uses `Subsingleton`. At a finite place the field
is `Langlands.ClassFieldTheory.Global.decompositionField`, defined
using the image of the local Galois group. The identification of this
image with the stabilizer is `mem_range_decompositionHom_iff`. At an
infinite place the field is defined directly using the stabilizer.

The input here is the number-field extension with its chosen place.
The choice of a global group and a splitting field for the torus lies
earlier in X.9.
