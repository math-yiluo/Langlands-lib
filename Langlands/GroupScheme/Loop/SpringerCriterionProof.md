# The inverse orbit criterion and uniqueness of framed sections

`Langlands.GroupScheme.Loop.SpringerDatum.criterion` proves
`CriterionStatement` by combining `loopCriterion` and `sectionUniqueness`.
Both results hold over an arbitrary coefficient algebra \(A\).

## Testing a loop class

Assume that \(G\) is flat and locally of finite presentation. By `ofCoset_mk`
and `mem_fibre_iff`, the class of \(g\) belongs to the fibre precisely when
the trivial left torsor with frame \(g\) admits an equivariant map with the
prescribed frame value.

For a trivial torsor over \(B\), `unitValue` evaluates such an equivariant
map \(s\) at the unit to give a point \(y:B\to V\) over the original base.
Given \(j:Z\to B\), `overIso` identifies \(Z\) over the original base with
the same scheme viewed over that base via \(B\). Under this identification,
`SectionMap.value_comp` gives the value \(y|_Z\) at the restricted unit.
Applying `SectionMap.value_smul` to the unit gives `value_of_trivial`,
\[
  s(g)=g\cdot(y|_Z).
\]
Conversely, `unitValue_surjective` lifts any \(y\) to a section of the
pulled back target and takes its orbit map. The action law makes this map
equivariant, and the unit acts as the identity.

Now let \(B=\operatorname{Spec} A[[t]]\) and \(Z=\operatorname{Spec} A((t))\).
At the frame, the section condition becomes
\[
  g\cdot(y|_Z)=\gamma|_Z
  \quad\Longleftrightarrow\quad
  y|_Z=g^{-1}\cdot(\gamma|_Z).
\]
Thus evaluation at the unit gives a witness to `IntegralOrbit` from a
section. The orbit map of any such witness gives a section in return.
This tests classes in the image of `ofCoset`.

## Uniqueness on an arbitrary framed torsor

Assume that \(V\) is separated over the original base. Two elements of
`D.Sections x` both take the frame to the restriction of \(\gamma\).
Injectivity of the pullback adjunction equivalence `TwistBaseChange.point`
therefore gives equality of the two equivariant maps after composition
with the frame. The pullback of \(V\) to the disc is separated, so
`Framed.ext_of_frame` gives equality on the entire torsor. Subtype
extensionality yields `Subsingleton (D.Sections x)` without choosing a
trivialization of the torsor.
