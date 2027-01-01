# Forward inclusion of the maximal auxiliary term

`ParticularForwardStatement` is a conditional assembly of the forward
construction in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.9.7, pp. 931–932, with the conventions of vol. 1,
III.6.2, pp. 380–381. The statement concerns one expansion `E`, its torus
refinement `K`, one normalized exceptional pair `p` and the particular
maximal extension `M`. This file states the assembly and specifies its
inputs.

## Specializing at the chosen tests

For a presentation `R` and `L : Nonstandard.Auxiliary R.U R.W`, take
`E = ⟨L.system, L.parameters, places, centralizers, L.index, chambers⟩`.
Use the chosen chamber system at `L.index`. Membership of `p` in its
fibre at `L.z` gives normalization and `p.classOf = L.z`. Thus
`L.exceptional` gives exceptionality, including particularity of the
triplet. The level premise is `GoodLevel` at this same parameter. No
enlargement of the set of places or comparison of different levels occurs.

At a test `t : L.Test`, use the comparison for the original test class
`(E.S.input E.i).ordinary.classOf t`. The triple in `Lifted` is independent
of the test. The index in `Projects` belongs to this comparison's `C.Y.H`
and may depend on the comparison. This formulation leaves `R`, `L.first t`
and `L.second t` unchanged. It makes no numerical claim about evaluations
of the two descended tests.

## The index and the central parameter

The matrix `N` implements the twist on the very same parent frame `A` as
the parameter calculation. The fixed extension equations are those of
`ParticularDual.Maximal`. The rigidity premise implies trivial ambient
dual centre, since each central element commutes with the dual of the
datum. The relevance predicate must be the geometric one of
`ParticularInclusion`. Normalization away from the given places and
source charts for `M.D` are explicit hypotheses. `ParticularInclusionStatement`
uses the target, matrix root, Galois norm and diagram approximation inputs
to give `Included` and the unique family index up to global equivalence.
The output applies to **each** matrix realizing that equivalence.

`Child A j` requires two geometric comparisons for the actual family
representative. One identifies the child frame and its change of parameters
with the maximal conorm and endoscopic roots. The other supplies the inner
chart and the outside comparisons of `DescentChild.Geometry`. These are
required only at representatives equivalent to `M.D`. They include no
choice of child parameter. The parent centre statement and the geometric
lift comparison feed `ParticularLiftStatement`. Its central pair at `j`
meets the criterion of `DescentChild.EligibilityStatement` before any
transport along the forgetful map. This uses the level and ellipticity
conditions of VII.5.3, p. 817.

## The triple and its image

A section `b` exists by surjectivity of `K.q`. Any prescribed section can
be used, including that of the Weyl transport. At `b (.inl j)` the raw lift
and eligibility give `z : K.Triple p`. The result retains `Raw`, including
full child centralizer, the Weyl equivalence and uniqueness of the torus
coordinate before chamber adjustment. The norm's Weyl map itself is
bijective.

Use the pinned position `a` from `ParticularProjectionStatement` at this
base point. For every choice of the other tags, the hypothesis `Reads`
is the adjoint image formula of VII.5.2, p. 815, on **all** triples with
these tags. The label of `C.π z` has element one and full Weil extension.
This identifies a unique ordinary index `h₀` and gives `C.π z = h₀`, so
`z` defines a member of `K.J p C.Y C.π h₀` as in VII.5.3, pp. 817–818.
The statement assumes the displayed geometric chart and labelling
comparisons. It neither constructs them for arbitrary abstract systems
nor proves that this fibre has only one member.
