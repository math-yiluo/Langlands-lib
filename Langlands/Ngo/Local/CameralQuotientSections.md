# The normalization quotient on a cameral disc

For a toral arc $a$ over $K[[t]]$ with finite cameral algebra,
`cameralSectionsEquiv` identifies the global sections of the sheaf
quotient for the spectrum of `normalizationMap a` with
`Local.normalizationQuotient a`. This is the affine comparison underlying
the local expression for the invariant dimension in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Corollary 4.9.4, printed p. 70,
as used in §5.7.2. It is a comparison for the specified map of spectra.
Identifying a geometric normalization with this map is a separate step.

The equivalence is the inverse of `Defect.Affine.quotientEquiv` for the
homomorphism from the cameral algebra to its normalized algebra, with
$R=K[[t]]$. The structural projection to $\operatorname{Spec} K$ is the
composite through the disc. For $w$ in the Weyl group,
`cameralNormalizationSquare` uses `normalizedAction_map` to obtain a
commuting square with the spectrum maps induced by the two algebra
actions at $w$. Thus the scheme endomorphisms correspond to the inverse
geometric translation. `cameralSectionsEquiv_pull` checks the action
on classes of functions using `project_natural` and surjectivity of the
map to sections. This gives exactly `quotientAction a w`.

For any square mapping this local morphism to a morphism over $K$,
`restrictCameralSections` pulls sections back and applies the equivalence.
If the maps on the two levels of this square intertwine the given global
endomorphisms with the local spectrum maps, `restrictCameralSections_action`
identifies the restricted action with the local quotient action using
`Defect.pull_square`.
