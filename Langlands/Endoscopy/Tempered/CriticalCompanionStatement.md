# Grouped traces with a companion at a critical place

`CriticalCompanionStatement` treats the augmented spectral side of the doubled comparison. It specializes the Hecke coordinates using `CriticalRow.linear`, the linear parameter of the assembled seed. The fixed data and the order of selection of the model and place agree with `CriticalSpectralStatement`. The new spectral side has an extra piece, indexed by `none`, separate from every ordinary simple datum. Its member at the principal coordinate is unchanged.

## The two coordinates

Fix a lifted simple datum `e`, the covering and spectral bounds at the seed, and an enumeration of the infinite places compatible with the pure test. As in the ordinary comparison, the selected place is determined before specifying the component forms. It is also possible to use any place over the testing set for Mok. The principal forms and packet expansion must meet the stated genericity, identity, realization, spectrum, label, rotation and kernel hypotheses.

The companion uses a coordinate `v₀` in the same family system, its Haar measure, a `CompanionAction` on its symmetric tests and an irreducible decomposition of the negative space. Assume lifting at `v₀`, finite-dimensional range on each bound, and the two product trace identities with the companion forms `Xᵥ` at `xᵥ`. Require isolation of the principal expansion for every resulting companion model and packet expansion, and finite interpolation for the local basis.

The companion projection is surjective. The endoscopic and operator forms of the companion on all symmetric tests equal the Levi and twisted traces respectively. The augmented left side on a family is the sum of the weighted ordinary traces plus

$$
\tfrac18 \bigl(U_{\mathrm v}.\mathrm{levi}(f^{\mathrm v})
     - X_{\mathrm v}.\mathrm{op}(x_{\mathrm v},f^{\mathrm v})\bigr),
$$

where $f^{\mathrm v}$ is the companion member. The principal place admits an expansion satisfying `FamilyPlace.Ready` for this augmented side.

If the augmented sum on every family equals a fixed complex multiple of the principal signed elliptic sum, all the ordinary simple fibres are empty, there are no negative summands and the companion forms agree on every test at the companion coordinate. The comparison identity is a hypothesis of this last implication. The result does not identify the two parameters or derive that global identity.

## Mathematical origin

The specialization combines the critical place argument with the extra trace in the coupled case. The coefficient of each negative summand is $1/4$, coming from the difference of the identity and the involution in the term with prefactor $1/8$.

* J. Arthur, *The Endoscopic Classification of Representations*, §5.2, pp. 265–268, (5.2.11)–(5.2.13), Assumption 5.4.1(c), p. 285 and (5.4.11), p. 293, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, (6.2.10), p. 163, Assumption 6.4.1(c), p. 178 and (6.4.21)–(6.4.22), pp. 184–185, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
