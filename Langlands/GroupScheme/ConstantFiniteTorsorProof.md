# Proof of the constant finite group torsor criterion

`Langlands.GroupScheme.constantFiniteTorsor` proves
`ConstantFiniteTorsorStatement` with independent universes for schemes and
group labels.

The proof uses `group_finite` and `group_etale` for the structure morphism,
`sectionHom_hom` for the sections and `sectionsColimit` for the coproduct.
The three point formulas give the group law on constant points and
`point_groupIso` identifies the corresponding points after every base change.

For an action `A`, `A.component_smul` computes its restriction to each copy
of the scheme. `A.pullbackAction_smul` gives equality of the action maps
under the group comparison. Both calculations hold before introducing any
covering assumptions.

Finally the proof takes `A.torsor h` for the given graph coproduct `h`.
The shear in this bundle is invertible by `A.isIso_leftSMul h`, since it
identifies the product coproduct cocone with the cocone of translated
graphs. The bundle uses `Over.mk f` and `A.modObj` directly. Reflexivity
therefore proves both the equality of objects over the base and the equality
of actions after transport.
