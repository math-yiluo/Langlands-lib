# Stable labels of the potential product sources

The stable coefficients in James Arthur, *A stable trace formula I*, §7,
(7.3)–(7.4), are indexed on the groups that supply the transfer. This
parametrization retains those groups in the rearrangement of §10,
pp. 139–140, even when more than one pair has the same transferred image.

`sourceCase` selects the enlarged group for the distinguished term and
the enlarged auxiliary case for a proper datum. `sourceImage` is the
identity on labels in the former case and the partial transfer image in
the latter. `Parameter` includes the datum, stable elliptic admissible
label, image coordinate in the specified part, and the original and
added factors giving that coordinate. `Parameter.ext` shows that the
datum and the label already determine all of these. Equality of the
images determines the coordinate and injectivity of the endoscopic
product determines the two factors.

For an identity part, `sourceEquiv` identifies the potential source
indices with these parameters. In the proper case the lower-family law
identifies membership in the lower elliptic set with ellipticity of the
source label. In the distinguished case ellipticity and the identity
part give the required unipotent membership. One composite is the
identity by cases. For the other, parameter extensionality reduces the
proof to the label, recovered from the image in the distinguished case.
`parameter_label` and `parameter_factors` check agreement with the source
label and factors used in the restriction columns.

The additional toral image condition of `UnipotentToralImages` concerns
support under the transfers of §§4–5. Under that condition the proper
source lies over the identity if its image does. `label_unipotent`
therefore places the elliptic source in its unipotent subset, and
`ofProduct` derives admissibility when constructing a parameter from
an elliptic label with a given factored image in the identity part.
The equivalence itself only uses the lower families and the identity
part, and retains the original admissibility condition.
