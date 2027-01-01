# Centralizers and component indices in a semisimple slice

`Descent.SliceCentralizerStatement` concerns a [slice](SemisimpleDescent.md)
over a nonarchimedean local field \(F\) of characteristic zero. Write \(p\)
for its base point and \(j:M\to G\) for `Slice.inclusion`, the given
identification with the neutral component of the twisted centralizer followed
by inclusion. Assume \(G\) connected reductive and \(\theta\) of finite
geometric outer order. The slice map is \(s(z)=j(z)p\).

There is an open identity neighborhood \(U\subset M(F)\), invariant under
\(M(F)\)-conjugation, with the following properties.

* For \(z,w\in U\) and \(g\) over \(F\) or \(\overline F\),
  \[
    g^{-1}s(z)\theta(g)=s(w)
    \quad\Longleftrightarrow\quad
    g^{-1}p\theta(g)=p,\qquad g^{-1}j(z)g=j(w).
  \]
  Both conditions on the right are required.
* Write \(Z\) for the full twisted centralizer of \(s(z)\) on rational
  points and \(C\) for the full ordinary centralizer of \(z\) in \(M(F)\).
  Then \(j(C)=j(M(F))\cap Z\).
* Given semisimple centralizer models at \(s(z)\) and \(z\), the images
  in \(G\) of their neutral components coincide as subgroup functors.
  In particular their rational points satisfy \(Z^0=j(C^0)\), where
  the superscript means rational points of the algebraic identity component.
  The [component count](../SimultaneousTransfer/Centralizer.md) satisfies
  \[
     [Z:Z^0]=[Z:j(M(F))\cap Z]\,[C:C^0].
  \]

The transporter formula comes from [geometric separation](GeometricSlice.md)
at the pair \(p,p\), followed by cancellation of the common base point.
Density of local points of smooth connected groups gives the neutral
comparison by factoring through the represented stabilizers. The last
formula is multiplicativity of the index. It identifies the extra factor
to check in `Chart.SliceMeasures` of [slice restriction](SliceRestriction.md).
Its constancy along a branch and the choice of Haar measures are separate
conditions.
