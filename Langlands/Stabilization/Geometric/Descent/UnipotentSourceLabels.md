# Stable unipotent labels at a fixed datum

`UnipotentSource.visibleEquiv` reindexes the source occurrences in the
elliptic recursion of James Arthur, *A stable trace formula I. General
expansions*, (7.3), p. 94, in the unipotent part used for *A stable trace
formula II. Global descent formulas*, §6 (6.6)–(6.9), pp. 79–82. This is
an internal indexing lemma derived from `UnipotentSource.Index`, the
uniqueness of the identity part and `ToralImages.preservesIdentity`.

An optional representative selects the coefficient `problem`. For a
proper representative it is the auxiliary problem given by the resolved
system. The empty option selects the distinguished problem itself.
`Visible` at a representative consists of stable elliptic unipotent labels
with an image in the extended basis, requiring the problem to be
quasi-split. The principal image is the label itself. No transfer value
or stable coefficient has to be nonzero.

The map `read` forgets the coordinate of the image and retains the
representative and stable label. For proper representatives the toral
image hypothesis shows that the stable label is unipotent. The image
map is a function, so the coordinate that was forgotten is unique.
Conversely a visible unipotent label has image in the unique unipotent
part. This recovers the required coordinate and unipotence gives source
admissibility. The principal case uses the identity map and the same
uniqueness of the part. Thus the equivalence keeps distinct preimages of
the same extended label separate.

`read_label` identifies the corresponding stable Levi label and
`read_project` recovers the image. Given matching transfers on the proper
list, `tests` selects the proper test transfer or the identity transfer.
`entry` then reads its matrix entry as the transfer of the source image.
