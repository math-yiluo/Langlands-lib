# Regular orbits of the complex root reflection group

`ReflectionRoot H` packages the normalized root and coroot pairs in the
generators defining `rootReflectionGroup H`. A pair $(α,h)$ has $α(h)=2$
and $h=[e,f]$ for vectors of opposite weights $α,-α$. Its `reflection`
acts by $Λ\mapsto Λ-Λ(h)α$. Its `wall` is the real form $Λ\mapsto\Re Λ(h)$.

For a split Cartan of a finite-dimensional complex Lie algebra,
`ReflectionRoot.orbit_injective` proves that the orbit map is injective
at $Λ$ if $\Re Λ(h)\ne 0$ for every such pair. The proof realizes these
walls and involutions as a `ReflectionArrangement` and uses the regular
stabilizer result of `ReflectionGalleryStabilizer`.

* A finite-order linear transformation fixing the displacement of a vector
  fixes the vector, as iteration adds successive copies of the displacement.
  Apply this to a product of two reflections for the same root. Their
  product fixes the root and all displacements are multiples of it.
  Thus the reflections agree and separating by duals gives the same
  coroot. The indexing set is consequently finite by finiteness of the
  adjoint weights.
* Proportional real walls give proportional complex evaluations by also
  testing on $iΛ$. The product of the reflections preserves the evaluation,
  so its displacements lie in both kernels and are fixed. The same
  finite-order argument identifies the reflections.
* The lift in `RootReflectionGroupFiniteProof` transports the opposite
  weight vectors and their bracket by a Lie automorphism. This gives
  pullback of the wall forms and conjugation of the corresponding
  reflections.
* `exists_int` raises a nonzero vector of one root space by the positive
  operator of the other root's $\mathfrak{sl}_2$ triple until the next
  iterate vanishes. The primitive vector has natural-number weight by
  `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`, and each step raised
  the weight by two. Thus the original root-coroot pairing is integral.
  Its reality ensures that on a real wall the associated reflection
  leaves all real wall evaluations unchanged.

Finally, `closure_range` uses subgroup induction on the original definition
of the root reflection group to show that these involutions generate it.
