# Proof of the restricted packet expansion and sign projection

`packetProjection` proves `PacketProjectionStatement`, which is not
conditional on any other statement. The private lemma `restricted_expansion` gives the first
conclusion, and `project` with `copies` gives the second. Extend a tuple of
occurrences on `S` by the unique unramified choices away from `S`. Both
exceptional sets, for the local pairing and for ramification, are contained
in `S`. Restriction to `S` recovers the tuple, and any occurrence outside the
image must have zero value. Thus sums over all restricted occurrences can be
computed on the finite dependent product of local occurrence types. There the
restricted pairing and the tensor value are products on `S`. Distribution of
the product over the local sums gives the first `HasSum`.

Multiply each such sum by the prescribed character at the negative of its
argument, sum over the component group and divide by its cardinality.
For each occurrence the resulting coefficient is the normalized character
sum for the difference of the two additive characters. `AddChar.sum_eq_ite`
evaluates this coefficient to the indicator of equality. Restricting the sum
to that subtype implements the sign condition. Taking the product of this
index with the finite type of copies preserves absolute summability and
multiplies the sum by its cardinality.
