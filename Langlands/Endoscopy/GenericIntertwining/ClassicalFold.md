# Orbit sums along a classical relative Weyl path

`ClassicalFoldStatement` constructs an auxiliary path for the reduced root
product in AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, proof of Lemma A.6.1, pp. 155–156. In the coordinate model of
`ClassicalTits`, for Galois action $σ$ use the label
$$
 f(α)=\begin{cases}α&σ α=α,\\α+σ α&σ α\ne α.\end{cases}
$$
For an involution this is the sum of the distinct orbit elements. The label
can be shared by a fixed coroot and a two-element orbit. For example in
unitary type $A_2$ the two simple coroots are exchanged and their sum is a
fixed coroot, so all three have the same label.

For three standard Levi data and two relative signed transformations, the
statement provides two `LiftScalar.Path` objects. One uses all positive
absolute coroots, the other their label sets, and both use the same signed
maps. Each of the two step inversion sets, the direct inversion set and
the returning set on labels is the image of the corresponding absolute set
by the first Levi's label function. The returning set has the whole positive
fibre over each returning label. These are coordinate claims under
`Levi.Standard` and `Levi.Relative`. They do not classify the fibres or
identify their pinned Weil representations.
