# Localization of torus cocycles over the geometric adeles

`adelicTorusLocalization` proves `AdelicTorusLocalizationStatement` for a
torus $T$ over a number field $F$. It works with locally constant cocycles
on the absolute Galois group and uses the embeddings and evaluation maps
in the statement. The local classes are taken at finite and real places.
Complex places enter the construction of adelic points.

## Passing between local classes and cocycles

A representative $z$ has identity class precisely when there exists a
point $x$ with $z(\tau)=x\tau(x)^{-1}$ for all $\tau$. Indeed, the quotient
relation between $z$ and the constant cocycle $1$ says that
$1=x^{-1}z(\tau)\tau(x)$ for every $\tau$. The proof of `class_one` uses
both directions of this relation after passing to the underlying quotient.

## Finite support

By `finite_level` in `AdelicTorusDescent`, an adelic cocycle is the inflation
of a cocycle $a$ over a finite Galois splitting field $E/F$. At each place,
`absProj_inflate` identifies the prescribed local projection of the
inflation with `loc` applied to $a$. In particular, any representative
witnessing `IsFiniteComponent` has those very values.
`loc_eventually_trivial` in `AdelicTorusFinite` supplies an integral point
trivializing this local cocycle outside a finite set. Using that set as the
exceptional finset, `class_one` gives the first assertion.

## Triviality detected by the components

At the same finite level, the local cocycle is locally constant because
it factors through the locally constant map $d_p$ to the finite Galois
group. Hence its class is a component of the inflation, and at a finite
or real place the hypotheses and `class_one` give a trivializing point.
At a complex place the completion is algebraically closed. The algebra map
into its algebraic closure is surjective, so every local Galois automorphism
is the identity. The cocycle law then forces the cocycle to be one.

Thus `fin_injective` applies at all places and gives a single adelic point
at level $E$ trivializing $a$. Extending this point to the algebraic closure
preserves the coboundary formula by `conj_up`.

## Realizing prescribed classes

Choose a finite Galois splitting field and extend the specified family by
the identity class at complex places. The lemma `adapted` in
`AdelicTorusLocal` supplies local representatives constant on the fibers
of $d_p$ and identically one whenever the corresponding class is trivial.
At all finite places outside the given finset they are therefore one.
The construction `fin_surjective` produces a cocycle at level $E$ with
exactly these local values. By `inflate_cocycle` and `absProj_inflate`,
its inflation is a locally constant adelic cocycle and the chosen
representatives witness the required finite and real components.
