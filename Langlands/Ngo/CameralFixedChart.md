# Affine chart for the twisted fixed group

`Langlands.Ngo.Cameral.FixedChart.equiv` identifies the group of equivariant
families at a parameter $c$ on an affine test $T$ with the split group of
Weyl-fixed points over the test algebra. Choose a section $s$ of the auxiliary
torsor. Its image in the twisting torsor puts $c$ in split coordinates
(`param`). The test algebra is $R=\Gamma(T,\mathcal O_T)$ with the resulting
map from the invariant algebra $A$. Write $B$ for the Cartan algebra. The
split group consists of the Weyl-compatible characters with values in
$(B\otimes_A R)^\times$ as in `FixedWeil`.

For a map $g:U\to T$ and a lift $p$ in $g^*s$, `joint` maps
$b\otimes r$ to the product of the value of $b$ on the lift and $g^*r$.
`equiv_spec` says that applying this map to each character of the split point
recovers the family value at $(g,p)$. Here $U$ can be any test scheme.
`joint_injective` recovers the lift from this ring map for fixed $g$ and
section, by evaluating on $b\otimes 1$. `joint_weyl` describes the change
under Weyl translation.

The proof uses the affine adjunction. `existsFrame` realizes a map from
$B\otimes_A R$ to global sections by constructing $g$ from the second factor
and the lift from the first. On the spectrum of the tensor product this gives
a universal frame. `specialize` expresses evaluation at every other frame in
the chosen section by pulling back the universal value. This proves existence
and uniqueness of the matching split point, with the Weyl condition obtained
by specializing to the translated universal frame. Conversely, `joint`
applied to a fixed point gives the data of `FamilyChart.existsUnique`, hence
a unique family. The matching equation respects multiplication, so the two
constructions give a multiplicative equivalence.

`familyRes` restricts families along a parameter-preserving map.
`equiv_naturality` compares this to the map on split points for compatible
sections on affine tests. `equiv_reframe` identifies restriction from the
original torsor to the auxiliary one with the identity in the corresponding
charts. Both follow by checking the matching equation on pure tensors.

This internal comparison relates the split fixed Weil group of Ngô,
*Le lemme fondamental pour les algèbres de Lie* (2010), §2.4.1, to the
twisting construction in §2.4.4. It uses the scheme-valued family definition
of `CameralTwistedFixed` and works without assuming that the test is reduced.
