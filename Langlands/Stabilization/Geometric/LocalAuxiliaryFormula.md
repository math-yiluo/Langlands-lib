# The supplementary formula at each localization

In Arthur, *A stable trace formula III*, §3, Proposition 3.1(b′) on
p. 30 uses the full parabolic null space for a nonprincipal elliptic
datum. Corollary 3.2, p. 39, gives its compact correction (3.9).
`SupplementaryDatum` records global ellipticity and nonprincipality and
identifies a local representative. The two constructions here have
separate conclusions about the ellipticity of the localization of that
same global datum.

`SupplementaryDatum.Corrected` records the two maps on `G.zeroTests T`.
The target for `ε` is the intersection of the full central orbital image
and `V`, taken in the constructions to be the kernel of restrictions to
the specified family of Levi subgroups. Full cuspidality uses a family
covering the proper Levi subgroups. The map `c` takes values in the
compact orbital image. The defining equalities are the geometric
height-sum identity and localization condition of `RealizesAt`, the
identity `c = ε + θM` in the almost compact orbital space, and the
prescribed values of `c` on the specified regular locus. Pairing
separation determines `ε` uniquely and addition of the correction
then determines `c` as an orbital class.

`Corrected.integral` descends the stable weighted sum along the full
character projection. `project` computes it on each geometric lift and
`character` proves (3.2′) for every distribution in the projection
image, hence also on any basis. `correction_mem` and `correction`
recover the full character of the correction and evaluate (3.9) there.
`nonelliptic` shows that both `ε` and this integral vanish at a
nonelliptic localization, while `c` then represents `θM`.

Both constructions assume the corresponding prior comparison, a
stable compact modification with its regular-row identification,
and compact row data giving translation and support.
They use a locally constant full character, compact height fibres of
the central subgroup, surjective central lift and the indicated
centrality. Both select a height section internally.

* `elliptic_formula` uses `elliptic_construction` with the individual
equations, matching, prior germs, finite-dimensional local tests,
matching germ data and full central membership of the correction.
Here `LowerParameters` supplies the intermediate elliptic transfer
data and the individual descent family supplies the cuspidality tests.
* `nonelliptic_formula` uses nonelliptic descent, its ordinary identity
and the supplementary equations. These imply vanishing of the entire
unmodified supplementary distribution by `supplementary_zero`.
The resulting map from `nonelliptic_map` is zero. To obtain the compact
part, use `exists_sliced` for the zero weighted functional, represented
at every parameter by the zero test. Its uncorrected regular rows vanish,
and their translation is automatic. `LowerPlacements.admissible`
handles the intermediate terms as described below. The compact row supplies the
translation and bound for the **modified** rows. Separation on the given
regular set forces the interpolated uncorrected class to vanish, leaving
a compact representative of the correction itself. This branch needs
no prior full central membership assumption on the correction.

## Intermediate terms at a nonelliptic localization

The double sum on p. 37 has an outer index \(L\) and an inner datum
over \(L\). For every intermediate \(L\), `LowerPlacements` assumes
a faithful dual Levi placement. For each inner datum it assumes a
representative \(z\) in the fixed Levi centre and the implication
that a principal datum has central parameter, the image of \(s z\)
under the placement. There is no ellipticity hypothesis on the
localized Levi datum in these inputs. `LowerParameters.placements`
forgets the extra transfer information in the elliptic setting.

If a term were principal, the image of \(s z\) would commute with
the image of the dual Levi. Injectivity and centrality of \(z\)
then imply that \(s\) commutes with the dual Levi. Untwistedness
puts \(s\) in that group, contradicting the localized noncentrality
of the supplementary datum. Thus `LowerPlacements.proper` rules
out each principal term. This gives admissibility for every test
and lets the compact modification use its vanishing law for the
other terms, with arbitrary finite outer and inner index sets.

The space in `Corrected` uses `h : H.HeightComparison D`. This relates
the projected slices to the full chart by finite covers modulo kernel
translations. It is the same comparison for the almost compact target
and for the compact modification in `elliptic_formula`.
