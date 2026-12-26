# Transport with a prescribed target measure

This is a local step for the component-group orbits in Arthur, *A stable
trace formula II*, §1, pp. 11–13, around (1.4). The normalization uses the
ratio in Arthur, *A stable trace formula I*, §1, pp. 18–19, (1.4).

`DeterminesMeasure D k` says that two invariant quotient measures for the
same point, realizing the same ratio against one basis element, coincide.
This is an explicit hypothesis. Uniqueness of the ratio for a given measure
is the converse issue.

`OrbitalTransport.moveTarget` postcomposes the quotient equivalence with
left translation by the inverse of an element of the height subgroup. The
new measure is the pushforward, and the orbit map is unchanged by the
simultaneous change of point and coset representative.

`OrbitalTransport.changeTarget` treats two unipotent endpoints with the same
label and ratio. Assuming the second detects conjugacy, equality of labels
gives ordinary conjugacy. Height correction replaces the conjugator by one
in the height subgroup. The change of representative preserves the integral
and its convergence. Thus the moved measure has the prescribed ratio, and
`DeterminesMeasure` identifies it with the second measure.

Finally, `transport_of_conjugateAt` starts with a transportable source and
an endpoint conjugate to the translated source up to the descendant. Under
compatibility of the action on tests and labels, the transported lift has
the target label and the source ratio. Equality of the given ratios now
allows the preceding change of endpoint. This argument assumes transport
exists to some lift for each local lift of the component group element.
