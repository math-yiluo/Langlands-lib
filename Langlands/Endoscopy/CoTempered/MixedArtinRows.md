# Ordinary labels for the mixed GL rows

`MixedOperators.RowContext.labels` proves `Nonempty r.Labels` for every row
context. This supplies the ordinary representation data in the mixed comparison
of AGIKMS, Corollary 4.5.3 and §7.6. The construction uses the full geometric
correspondence specified in the context.

`assemblyOfFull` expresses this correspondence as an assembly from a
supercuspidal correspondence. Use `rowLabel` for its Artin label. The row
parameter condition gives the required Langlands heads by `HasParameter.rowLabelHead`.
`rowLabel_center` puts every segment of a positive tempered row at center zero.

For a mixed shape, `Shape.baseBlock` gives an Artin block with the full
character of its irreducible tempered base. Write $m$ for its symmetric power
degree and $\Delta$ for its singleton label's segment. `ArtinBlock.adjusted`
replaces the degree by $d$ and twists by $(m-d)/2$. Its character keeps the
same Weil factor, and its segment starts at the corresponding twist of the
original base. The three label computations use this same $\Delta$.

* `Shape.rowLabel_source` gives the Speh multisegment of length two.
* In `swap_label` the symmetric power is evaluated on the Artin diagonal.
  Its weights give a string of twists of the adjusted degree-zero parameter,
  hence exactly `memberLabel` of $\Delta$. This is the head label of the
  specified swapped base row. Equality of degrees and `segmentRow_of_memberLabel`
  identify that representation with the segment socle.
* On the Deligne diagonal the character is multiplied by the trace of the
  standard plane. `diagonal_label` uses the symmetric power recurrence and
  additivity to get the two adjusted degrees $m+1$ and $m-1$ for $m>0$.
  These are the union and intersection of the two half-shifts. When $m=0$,
  only the union occurs.

These identities give the shape field for the actual swapped base row, with
center zero inherited from the tempered base.
