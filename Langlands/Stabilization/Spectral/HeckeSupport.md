# Finite Hecke support at a fixed infinitesimal character

`HeckeSupportStatement` concerns the sum over away data in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. It is a derived finiteness result for the $M=G$
contribution, based on finite length at a fixed infinitesimal character and
finite level, orthogonality of distinct labels and `SelectedMainStatement`.

Take a height datum `B` with a slice, a twisting automorphism preserving the
canonical split centre, a restricted level `L`, a finite set `V` of finite
places and an integrable restricted tensor at this level. Fix an infinitesimal
character $\nu$ and any family of labels with this character whose scalar
functions on the away group distinguish them (`DistinctLabels`).

* For any open subgroup $J$ of the finite adelic points, only finitely many
  of the selected spaces `mainSpace` contain a nonzero $J$-fixed vector for
  the canonical right action.
* Only finitely many labels have nonzero `mainOp` at **any** frequency.
  Thus one finite set works simultaneously for all height frequencies.
* `TraceNormEstimate` holds on the entire family. Each compression is trace
  class, the traces are measurable up to null sets, and the trace norms have
  integrable majorants whose integrals are summable over the labels.

The assertion allows infinite-dimensional selected spaces. Summing over
different infinitesimal characters at the same radius and treating proper
Levi contributions require separate estimates.
