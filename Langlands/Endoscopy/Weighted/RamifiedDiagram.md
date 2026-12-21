# Cancellation on refined classes in the ramified case

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4(i),
pp. 154–155 and §6.1, p. 158, uses the action of integral adjoint points
on rational classes in a stable Lie class. The factor changes by a
nontrivial character while the integral stays the same. This module
connects the ambient action of `DiagramLieAmbient` to a row indexed by
rational classes refined under a covering group.

`RamifiedDiagram` keeps a finite Galois splitting field, the pinned root
and torus data for a match, a rational Lie base point in the associated
stable toral class, and the covering map into an ambient group with an
integral model. It requires the first-root condition and nontrivial
inertia for the **barred** action. The face and integral pinning enter
the construction of an integral ambient multiplier. The abbreviation
`d` is the orbit factor obtained from this diagram and splitting.

A `Refinement` identifies the acting group of `SCRefinement` with the
rational points of the pinned covering group. Its equivariant embedding
maps the projected class onto the stable toral class. For an equivalence
`idx` from the refined classes to a row's indices, `Changes` asks for
term transports between indices related by integral ambient conjugation
modulo the rational image of the cover. This is a hypothesis on the
individual changes of variables in the integrals.

`Refinement.cancels` assumes agreement of the row points with a prescribed
embedding and agreement of the factors there. The proof reads points back
through that embedding using `Function.extend`. The arbitrary value off
its image never enters the calculation, by `read_point` and surjectivity
of `idx`. `SCRefinement.representatives` then supplies representatives of
the entire stable class. Pointwise agreement identifies the orbit-factor
row with the original row, retaining its measures and scalar. From
`exists_ambient_multiplier` the proof obtains a multiplier different from
one. It applies `ambient_row_cancels`, reindexing the required transports
by `idx`. The result is cancellation for the given row, conditional on
the geometric data and transports above.
