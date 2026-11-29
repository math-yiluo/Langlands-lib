# Gluing descended sections on open charts

Fix an underlying scheme solution of a group-scheme Čech datum and an open cover of a
base test scheme. Give on each pulled-back chart a section compatible with the datum.
The two projections of a chart intersection are morphisms over the base.
`fpqcSectionDesc_overlap` checks the two restrictions of the descended sections by pulling
them back. They are then the corresponding restrictions of the supplied sections, which
agree by hypothesis. Faithfulness of pullback gives equality on the intersection itself.

`fpqcGlueSections` applies `Scheme.OpenCover.glueMorphisms` to these equalities. The glued
map is over the base because this holds on each chart. Its chart restrictions are the
individual descended sections, and those restrictions are uniquely determined by their
pullbacks. An affine open cover of the test scheme is one choice of cover.

If the pulled-back chart sections are restrictions of a single compatible section
on the pullback of the test scheme, `sectionRestriction_overlap` obtains their
overlap equality by functoriality. `fpqcGlueRestriction` descends and glues those
chart sections. Pulling back the glued map recovers the given section by uniqueness
of the glued map applied to the descent of the whole section.

The descent argument uses the full faithfulness in Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §6.1 Theorem 6(a), printed pp. 135–136. The literature ID is
`bosch-lutkebohmert-raynaud-1990-neron-models` and the retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
