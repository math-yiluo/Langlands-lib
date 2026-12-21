# Reindexing good occurrences under the parameter swap

The passage from tempered to co-tempered parameters exchanges the two
special linear factors of the Arthur parameter. This gives a comparison of
the block labels underlying the component groups used for the Aubert
comparison in AGIKMS §6.3. `SwapLabelsStatement` isolates the character
calculation before any component group isomorphism is chosen.

Let \(x\) be a key and \(y\) the key for a parameter \(\phi\) on the same
group whose swap is the parameter at \(x\). Assume the packet table
presents both keys and its block characters at \(x\) are linearly
independent. `ExchangesAt` asks that a permutation \(s\) of the labels
interchange the two special linear arguments of every block character,
and that \(s\) take good labels at \(x\) to good labels there.

Then \(s\) is an involution and preserves dimensions. Applying \(s\) to
the multiset at \(x\) gives exactly that at \(y\). There exists a
bijection of the good occurrences carrying each label to its image under
\(s\), preserving the isomorphism relation in both directions and
preserving the dimension of each occurrence. Repetitions are allowed.
The statement requires neither temperedness of \(\phi\) nor the vanishing
of the paired bad blocks.
