# Local spectral columns on the inducing tensor

This finite calculation for Arthur, *A stable trace formula I*, §6,
pp. 88–89, (6.6), separates the local inverse from the identification
of the ordinary characters at the level. `PlaceInverse.Supported` says
that the stable evaluation after transfer kills the common kernel of
the displayed local traces. The construction from `PadicCharacters.Rows`
has this property by its support condition.

`FibreInversion.Labels` consists of all tuples of local trace indices.
For a branch, `productEntry` multiplies the local entries obtained by
evaluating the stable rows on isolating tests. `assemble` weights the
finite ordinary character row of each tuple by this product and sums.
The tuple rows may vanish or have overlapping supports.

* `inverse_entry` applies the local inverse to a product of isolating
  tests. The result is one on the chosen tuple and zero elsewhere.
  Interchanging finite sums gives `inverse_assemble` for arbitrary tuple
  rows. `assemble_zero` allows the vanishing place to depend on the tuple.
* `Cuts` are linear maps from the branch's local inducing orbital classes
  to the local source tests. `column` applies the specified local traces
  after these maps and `stableForm` applies the transferred stable rows.
  For supported rows, `stable_expansion` expands the latter in the former
  with coefficients `productEntry`. Tensor extensionality reduces the
  proof to pure tensors, where the local expansions multiply. The place
  equivalence of the branch reindexes the dependent tuple sum.

The local cuts and their compatibility with actual limiting height
forms still have to be supplied in applications.
