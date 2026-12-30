# Global pair orbits for a fixed Levi datum

In the regrouping of (9.14) in Arthur, *On the transfer of distributions.
Weighted orbital integrals*, proof of Lemma 9.2, pp. 91–94, a pair of
endoscopic data contributes both an orbit of extensions and an orbit of
Levis in an ambient endoscopic group. The same comparison enters
*A stable trace formula I*, Lemma 10.2, pp. 133–134.

## The two actions

Fix the embedded global Levi datum of `ArithmeticRow.Inclusion`. Take
the orbit space `Classes` of the action in `GlobalExtensionAction`.
Each class $g$ has a selected extension mark and an elliptic ambient
datum realizing that mark. The quotient map from the Levi stabilizer
to `Outer` is onto. Hence `classify_eq` says precisely that a mark
belongs to $g$ when an element of the Levi stabilizer takes the
selected mark to it.

The subgroup `both g` fixes both marks. It maps onto the stabilizer of
the extension in `Outer`. It also maps to the automorphisms of the
ambient endoscopic datum. Indeed, an element fixing the ambient mark
normalizes its subgroup and takes the semisimple element into its
central coset. The multiplier can be moved to the left because it is
central in the ambient dual group. This is `mem_aut`.

An element in the kernel of the first map lies in the embedded
endoscopic Levi group. Incidence puts it in the dual of the ambient
endoscopic datum, so its automorphism is inner. The second map followed
by passage to the outer group therefore descends along the first. The
result is `forget`. The space `outer g` is the coset space of the
ambient outer group by the image of `forget`. Its base point has that
image as stabilizer. Thus `toStab` is onto. The criterion `mem_ker_iff`
says that a simultaneous stabilizer element maps into the kernel exactly
when it induces an inner automorphism on the ambient endoscopic dual.

## Scope of the pair construction

`WeylData.pair` takes the two outer groups finite and uses the actual
orders of the fixed-centre quotients of the two marks. `WeylData`
supplies positivity, the common global kernel ratio, restriction onto
the relative stabilizer for the ambient Weyl action, the Weyl actions
for the prime groups and the identification of their relative groups
with the kernels just described. The coset space describes one outer
orbit. Identifying it with geometric Levi classes in an endoscopic
group is a separate comparison.

`WeylData.actions` uses the identity on extension marks and the quotient
map on the Levi stabilizer. Coverage and separation follow from
`classify_eq` and `classify_selected`. For any enumeration by individual
marks, `classify_eq_lookup` proves that its classification by these
matrix actions is the original orbit quotient after looking up the mark.
