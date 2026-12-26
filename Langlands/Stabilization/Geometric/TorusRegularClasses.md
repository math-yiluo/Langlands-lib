# Ordinary and regular stable classes for a torus

Arthur, *A stable trace formula I. General expansions*, §1, pp. 17–19
and 21, uses ordinary orbital classes modulo the central torus in (1.4)
and their regular stable sums in (1.6). Here the global group has one
component and this component is a torus. The central data and finite
place set are arbitrary.

## Strong regularity

A torus is commutative on every test scheme. For every algebraic matrix
representation, the theorem on points of groups of multiplicative type
over the algebraic closure and naturality of matrix evaluation give
geometric semisimplicity. The point centralizer functor is the whole
group, so its closed representative is isomorphic to the torus. This
proves `Component.stronglyRegular_of_torus`.

Every local component in a tuple is a torus by surjectivity on component
tuples and base change. A geometric central translate conjugate to the
original point must be equal to it. Cancellation and the monomorphism
of the central inclusion then show that the translating point is the
identity. This proves regularity modulo the central torus.

## The ordinary orbit and the stable class

There is only one tuple of components. A frame from a component to
itself acts by the identity by the frame composition law. Geometric
conjugacy in this component gives equality after scalar extension, hence
equality over the original field by faithful flatness. It follows that
`StableRelated` is equivalent to belonging to the same ordinary orbit.
The local central translates assemble into a tuple, and ordinary
conjugation acts trivially.

`orbitalOfTorus` constructs the ordinary class of any height-domain
point. Its central stabilizer is trivial by injectivity of the central
embedding, so it is compatible with the character. The point itself is
its semisimple part. `stableOfTorus` equips any such ordinary class with
the structure of a regular stable class consisting of that one orbit.
The converse `RegularStableClass.orbits_eq_singleton` follows by applying
the orbit criterion to representatives of any two members. The ordinary
orbit still includes all the central translates of its lift.
