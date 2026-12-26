# Products of local factors and the gluing action

For the construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, the local objects of §§3.2–3.3 can be read directly from modifications
at the individual marks. This page describes the resulting comparison on
groupoids over a fixed test algebra.

Consider a smooth separated curve over a perfect field, a finite set of closed
marks with coordinates, a test algebra `R`, a characteristic `a` on the family,
and a reference pair `P` of this characteristic. The chosen `ReferenceSections`
are frames of the underlying torsor on the full family discs. For a mark `x`
the coefficient ring is `atPoint X x R`, the tensor product of its residue
field with `R` over the ground field. The local models use the restricted
groups over the power series ring of **this** coefficient ring and evaluate
the loop functors on the ring itself. This allows the characteristic to
depend on the test parameter.

* `LoopPicard` is the product of the resulting Grassmannians of the regular
  centralizer. `LoopSpringer` is the product of the Springer fibres with the
  twisted field spaces of prescribed characteristic and the reference fields
  in the chosen frames. `loopSmul` applies the local Picard action at each
  mark.
* `loopPicardEquivalence` and `loopSpringerEquivalence` identify the two
  groupoids of modification tuples with the discrete categories of these
  products. The comparison uses the stabilizer evaluation, affineness,
  flatness and local finite presentation of the respective groups, and
  affineness of the characteristic map for Higgs modifications. `discreteProduct`
  assembles the individual equivalences by taking their product and
  identifying tuples of discrete objects with a discrete tuple. For pairs,
  `pairProduct` first writes the indexed restrictions in terms of their
  direct pullbacks.
* Suppose the stabilizer evaluation gives the gerbe presentation on the
  specified open, this open contains the preimage of `rs`, and `a` lands in
  `rs` off the marks. `gerbe_loopSmul` identifies the operation on tuples
  produced by gluing and twisting with `loopSmul` under the two equivalences.
  At each mark `gerbeActionAt_apply` supplies the puncture formula for
  `section_smul`. The two evaluation lemmas compute the three entries in
  the resulting equality.
* When both the ground field and the test field are algebraically closed and
  the structure group is smooth affine, `geometricReferenceSections` supplies
  the needed frames. By `atPointEquiv` each coefficient ring is isomorphic
  to the test field. Apply `smoothDiscSection` to the restricted torsor.

This gives the comparison at the specified parameter with the given reference
pair. It makes no assertion that the frames are natural under change of the
test algebra, or that the products are represented by reduced spaces.
