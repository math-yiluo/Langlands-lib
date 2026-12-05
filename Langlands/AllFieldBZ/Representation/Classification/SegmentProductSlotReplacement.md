# Replacing an adjacent pair in an ordered product

Merge the two successive blocks and use a supplied product datum in the
merged block, as in the replacement step of Zelevinsky's §6.7.
`replacementFiber` updates the direct adjacent refinement at the merged
index. Each other block retains its original singleton datum.
`replacementFiber_socles` combines the replacement socle witnesses at the
merged block with the original witnesses everywhere else.

`concatenate_replacementFiber_segments` applies
`FiniteConcatenation.flatten_ofFn_adjacent` to the list of inner segment
lists. The singleton block indices agree with their original positions in
the prefix and are shifted by one in the suffix. This gives the original
prefix, the supplied replacement list, and the original suffix in order.
