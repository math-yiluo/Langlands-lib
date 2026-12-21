# Finite local detection when the parabolic meets every component

`FiniteLocal.coverResult` constructs `TablePlace.Detection` from `FiniteLocal.Cover`. This covers a connected group and the even orthogonal geometry with $G=PH$ in the connected convention of AGIKMS Remark D.2.2. Here $H$ is the open identity subgroup and $P$ is the full parabolic. The hypotheses and normalization of the table maps are specified in `FiniteLocalDetectionStatement`.

## From the Levi to sections

Apply `connectedLeviDescent` to the actual inducing family and its paired extension maps. The resulting `Branches` gives inclusions $i$ and projections $p$ for each occurrence of a connected class, including repeated copies. The chart projection $Q=P\cap H\to L$ has the same underlying map as the restriction of the full parabolic projection. Pull back $i$ and $p$ along it and twist both actions by the restricted half modulus. The resulting `Chart.inclusion` and `Chart.projection` have the same linear maps as before. `Chart.pairing` does the same for the common Weyl equivalence on each fixed class.

For a connected section $f$, `includeSection` first applies the inclusion $i$ on values and then uses the inverse of the restriction equivalence afforded by $G=PH$. Its evaluation on $y\in H$ is therefore $i(f(y))$. Test the full normalized output at $h\in H$ against a smooth functional on the full inducing representation. Its restriction is smooth on $L$, and its pullback along $i$ is a smooth functional on the connected inducing class. Since $w^{-1}nh\in H$ for all radical elements $n$, the tested inputs agree on every point in the integral. `Formula.compare` and `separate` give the vector identity
$$
 R_{\rm full}(\operatorname{includeSection}_i f)(h) = i\bigl(T_d(f)(h)\bigr).
$$
This is `Cover.restriction`, before the paired extension. It works even when the label $d$ is moved by the Weyl action.

## Diagonals and detection

`Cover.decomposition` uses the full list of restricted summands. The retractions imply injectivity, and summing the inclusion-projection composites gives the identity on the inducing space. Tag a copy by its fixed class when one exists. The fixed-class identification with the chosen inducing model is the identity. Commutation from `Branches.fixed` followed by the retraction gives the prescribed diagonal pairing. For an untagged copy `Branches.exchanged` gives zero after projecting the extension, and the unpaired calculation above shows that its normalized output still lies in the image of the inclusion.

`leviResolution` turns this decomposition into a block resolution on sections. Each fixed label has a copy by `Branches.onto`, and the occurrence equivalence of `leviResolution` preserves that copy in the sense of existence. In particular this applies to the unique generic inducing label, fixed by hypothesis. `GenericData.heredity` transports the Whittaker line to its induction and would transport genericity at any other tag back to its inducing label, contradicting uniqueness. To find a preimage under the paired operator, first undo the induced pairing equivalence and then apply the reverse normalized intertwiner from `InverseLaw`. This computation uses no scalar action on a Whittaker line.
