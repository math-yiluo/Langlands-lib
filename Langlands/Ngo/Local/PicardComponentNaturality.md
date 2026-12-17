# Change of point and Frobenius on the component sequence

`Langlands.Ngo.Local.PicardComponentNaturalityStatement` applies
the cameral comparisons to the geometric components in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9, with the
choice of point of §3.7.3 and the action of §8.2.4 in mind.

Let \(J\to G\) be the comparison of smooth commutative affine models
over the disc, intended for the neutral open and full regular
centralizer. Give the two geometric Picard groups the topologies
from their ind-scheme presentations and assume separately continuous
multiplication. Write \(g:X\to Y\) for the surjection on components
induced by a continuous homomorphism of these groups. Let \(u_0\)
send a loop of \(J\) to its component in \(X\), and \(w_0\) take
that loop to the generic cameral group via the loop map to \(G\)
and the given comparison \(l\).

For a cameral pair \((f,j)\) assume the valuation formula
\(e u_0=f w_0\) for a given isomorphism \(e:X\simeq X_*(T)_I\)
and exactness of the sequence from central components through
\(e^{-1}c\) to \(X\), then through \(g\) to \(Y\). Here \(c\)
is `centreToCoinvariants` for \(j\). Let \(d(n)=e^{-1}[n]\).

* Under `CameralRelabelling`, for the point translated by \(w\),
  with inertia homomorphism \(w^{-1}\pi w\), every cameral pair
  there gives a unique compatible identification \(e'\). The
  coweight map of \(w\) sends \(n\) to a representative of the
  same component \(d(n)\) in the new coordinates. Its image under
  \(g\) is therefore unchanged as well. All central classes agree
  in \(X\) and exactness persists.
* Under `CameralFrobenius`, identify inertia with a normal subgroup
  \(N\) of an arithmetic group. Take a lift \(F\), a representation
  \(\tau\) extending inertia on cocharacters, compatible maps of
  the coefficient and splitting fields and an adjoint map \(b\)
  on characters preserving the root lattice. Assume the inertia
  compatibility and branch evaluation formula of that comparison,
  and a map \(R\) of loops inducing the prescribed transformation
  on their generic images. The resulting automorphisms \(U,V\)
  satisfy \(Uu_0=u_0R\), \(Vg=gU\) and, for every \(F'\in FN\),
  \[
  U d(n)=d(\tau(F')n),\qquad V g d(n)=g d(\tau(F')n).
  \]
  On central classes one pulls characters back along the map
  induced by \(b\) modulo roots and applies the coefficient map
  to their values. Compatible continuous homomorphisms of the
  geometric Picard groups induce exactly \(U,V\) on components.

The statement concerns descent of the given cameral and loop
formulas. The construction of the models, the arithmetic action on
loops and the verification of the original valuation and exactness
hypotheses are separate inputs.
