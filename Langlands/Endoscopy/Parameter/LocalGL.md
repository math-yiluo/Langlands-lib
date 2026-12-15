# Local parameters for the general linear group

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.1 p. 16, §1.5 pp. 19–20 and §1.10 p. 29. All names below belong to `Langlands.Endoscopy.Parameter`.

## Sources and restrictions

In §1.1, $E$ is a characteristic-zero local field, either the base field or a quadratic extension. Supply its Weil group as `W` and its place type as `k`. The definitions work abstractly for any such group input. Only the topology on `W` enters the continuity condition. `WeilNorm` explicitly takes a topological group. `ComplexGL N` is the group of units of the complex matrices indexed by `Fin N`, allowing zero dimension as well. `SL₂` is the complex determinant-one matrix group.

| `LocalKind` | `LSource k W` | `ASource k W` |
|---|---|---|
| `archimedean` | $W$ | $W\times\mathrm{SL}_2$ |
| `nonarchimedean` | $W\times\mathrm{SL}_2$ | $(W\times\mathrm{SL}_2)\times\mathrm{SL}_2$ |

`weilIn` and `weilProj` include and project the Weil coordinate. At a finite place `deligneIn` includes the first special linear group. At infinity it is the trivial homomorphism. The **last** factor of `ASource` is Arthur's in both rows. `LHom` and `AHom` are actual group homomorphisms from these sources into `ComplexGL N`.

## Parameter conditions and classes

On restricting to $W$ by `lWeil` or `aWeil`, require continuity for the usual complex matrix group topology and semisimplicity of each element. `SemisimpleOnWeil` applies `Module.End.IsSemisimple` to the linear map of each matrix on $\mathbb C^N$. This tests diagonalizability over $\mathbb C$ individually, without a common choice of eigenbasis.

`AlgebraicL` and `AlgebraicA` require a polynomial per matrix entry, evaluated on the entries of the special linear factors with Weil coordinate one. `jointEntries` puts Deligne coordinates at `false` and Arthur coordinates at `true`. This is joint algebraicity. At infinity the left side is independent of the dummy Deligne argument, so one may substitute the identity in its polynomial variables. Conversely a polynomial in the Arthur variables alone suffices. The L-test at infinity is constant. This coordinate description uses that the special linear groups and their product are closed affine matrix varieties. Inverse entries are regular too, since the homomorphism sends inversion to inversion and inversion on each special linear group is polynomial by the adjugate formula.

`IsRepresentation` gives the three conditions of p. 19. `IsA` adds `BoundedOnWeil`, meaning compact closure of the Weil image in the complex general linear group. For a subgroup, bounded matrix entries also bound inverse entries, so in finite dimension this agrees with bounded image. `IsL` imposes the three representation conditions on the smaller source, **without a bound**. `ARep` and `LRep` are the corresponding subtypes. The setoid `conjugacy` uses one invertible intertwiner for every argument. Its equivalence laws use identity, inverse and product. `aClassOf` and `lClassOf` pass to the respective quotients `AClass` and `LClass`.

`TemperedA` requires triviality on the Arthur subgroup, applying the convention of p. 20 to the GL representation. `TemperedL` requires bounded Weil image. The class predicates ask for a representative with the given property. These properties are invariant under conjugation, which preserves the identity and carries compact closures to compact closures by a homeomorphism.

## Operations

For the nonarchimedean source `swapHom` sends $\psi$ to $((w,d),a)\mapsto\psi((w,a),d)$, the Aubert dual of §1.10. `swapRep` keeps the Weil restriction and renames polynomial variables by negating their Boolean index. `swapClass` uses the original intertwiner at the exchanged input.

Supply the normalized absolute value pulled back by reciprocity as `WeilNorm.norm`. Positivity and continuity are explicit, so `WeilNorm.half` is the continuous character $w\mapsto\sqrt{|w|_E}$ by multiplicativity of the positive square root. `WeilNorm.diagonal` places this value and its reciprocal on the diagonal in that order. For $x\in L_E$, `associatedHom` is the homomorphism

$$\phi_\psi(x)=\psi\bigl(x,\operatorname{diag}(|w|_E^{1/2},|w|_E^{-1/2})\bigr),\qquad w=\operatorname{pr}_W(x).$$

The Deligne coordinate in $x$ is unchanged. `restrictHom` takes Arthur coordinate one and `inflateHom` ignores that coordinate. For the general formula `RealizesAssociated` specifies a map on classes that gives the displayed homomorphism on **every** representative, including certification of its L-conditions. Given these conditions for all inputs, `associatedClass` implements the quotient map by reusing the intertwiner at the displayed argument. Validity of the L-conditions for arbitrary inputs is a separate mathematical assertion. No comparison with nilpotent pairs, classical signs or local Langlands correspondence is included here.
