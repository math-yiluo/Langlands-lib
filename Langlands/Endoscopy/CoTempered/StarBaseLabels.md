# Reading the Jacquet weight bases from the field labels

For the use of the co-tempered packet construction in the Jacquet
arguments of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §5.4 (pp. 102–103) and §7 (pp. 119–136), the bases of
the weight strings must agree with the Weil labels of blocks. This is an
internal compatibility result for two ways of recording the same data.

`StarBaseLabelsStatement` assumes `AubertFamily.WeilLabels A M`, which
identifies the names of the chosen bases `A` with the Weil classes of the
field models `M`. Then `A` gives `StarBases` for the same family. Within a
row two bases agree exactly when the traces on the Weil group divided by
the respective Arthur dimensions agree. Equal blocks across rows also have
equal bases. This includes even Arthur dimensions. If the naming of the
infinitesimal classes covers all Weil classes, every type equivalent to
the Weil label type embeds into the infinitesimal classes.
