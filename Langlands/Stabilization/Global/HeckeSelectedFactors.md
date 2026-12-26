# Selecting the local factors of the outside fixed spectrum

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
restricts the sum before (3.5.9) to representations unramified outside
$S$ and takes their local components at $S$. Here is a criterion for
performing this selection in the positive expansion.

Start with the place data of a localization $K$ with compact coordinates
$C$, including its local expansions and rows. The initial active set and
label map play no role. `fixedLabels` retains exactly those global
indices whose datum belongs to the finite set of retained data and whose
representation has a nonzero vector fixed under the outside units of
that datum. For each such index and each $v\in S$, `SingleFactors` asks
for a local index on the corresponding datum with unitary action and a
nonzero continuous linear intertwiner into the global action restricted
along $G(F_v)\to G(\mathbb A_F)$, using the inverse point identification
at $v$ for the group in question. `selected` chooses these local indices
separately and uses them with `fixedLabels`.

Assume the coordinate data, including the one-cylinder Haar calibration
with the given test scales, and the orbital, transfer, standard and
cuspidal hypotheses of `RowData` for a marking. Assume spherical support
on the selected localization. `HeckeSelectedFactorsStatement` gives a
comparison row model on that localization for the same marking. The
implication uses `SelectedFactorLemmas`, the criterion for local factors
and its hypotheses. It requires no compatibility between the different
single-place intertwiners and prescribes no multiplicity for their images.
