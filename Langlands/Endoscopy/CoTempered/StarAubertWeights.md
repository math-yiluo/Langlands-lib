# Weil labels of Aubert weight strings

The sign calculation in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§7.1–7.2, compares a
Jacquet calculation indexed by Weil representations with the middle
weights of the residual parameter. `StarAubertWeightsStatement` gives
an internal criterion for using the same labels in the two descriptions.

For each block, `starBaseTrace` restricts its character to the Weil
group and divides by the Arthur dimension. For a choice of bases of an
Aubert row, `StarReadsBases` says that two bases agree exactly when
these normalized characters agree as functions. This concerns equality
of bases and places no ordering on the occurrences of a repeated block.

Fix a realized case and such bases on its residual row. Assume the Weil
label type embeds into the type of infinitesimal classes. Then one can
choose an embedding carrying every occurring Weil label to the given
base. These images are fixed by duality and give the singleton middle
weight for each odd Arthur dimension. The embedding on unused labels
has no prescribed values.
