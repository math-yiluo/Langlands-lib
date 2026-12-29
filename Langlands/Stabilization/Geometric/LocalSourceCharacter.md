# Geometric distributions on central compact tests

In Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–29 and 33–39, the distributions in (3.1) and (3.2) have fixed
central character and the maps being evaluated take values in almost
compact orbital classes. This module justifies the extension of projected
distributions from compact tests modulo the centre to these classes in
the source height model.

Start with `arguments E`, the geometric distributions in the dual of the
row quotient for ordinary or stable evaluation. `projectCharacter` pairs
them with compact tests of the given central character. `characterGeom`
is the image in the dual of this compact test space. The definition uses
only the restriction of each functional to compact tests to determine
when two images coincide.

The key result `compact_components` concerns one geometric distribution
and one almost compact class. It gives a test compact modulo the centre
whose pairing agrees at **every** height. Indeed, the height terms with
nonzero pairing form a finite set by `finite_components`. Choose a
representative of the class. Cutting it to the central orbit of one
height produces a compact test modulo the centre. The cut multiplies
each component by the indicator of that orbit by `slice_acCut` and
linearity. Subtracting the cut therefore kills that height and creates
no new terms. Induction on the finite set and addition of the cut prove
the claim, including when several heights belong to one orbit.

It follows that a geometric distribution annihilating the compact tests
annihilates all almost compact classes. `extendCharacter` factors `form`
through the quotient by the kernel of `projectCharacter`, identified
with its range. `extendCharacter_project` computes the extension on any
lift, and `extendCharacter_compact` gives its original value on a compact
test. The extensions separate almost compact orbital classes by
`character_ext`, using separation for `form`. These statements concern
the projected distribution space and require no choice of a basis.
