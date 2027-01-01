# The supplementary map from the compact modification

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 36–39, uses the absence of a principal intermediate datum above a
nonprincipal \(M'\) to eliminate the lower terms on p. 37. This gives
the supplementary map on all of \(\mathcal H^0\) in (3.2′).

`StableCompactModification.LowerParameters` supplies the ambient transfer
data for each intermediate Levi, a central parameter for every index of its
inner sum and the identification of the principal case with centrality of
the attached element. No ellipticity condition on these attached elements
is needed. `LowerParameters.proper` uses `LocalizedLevi.noncentral` to
pass from global nonprincipality to the local representative. In the
untwisted setting `proper_of_nonprincipal` then excludes centrality even
after multiplication by the parameter and placement in the larger dual
group. Thus `LowerParameters.admissible` holds for every input, independent
of its stable image.

`AuxiliaryProjection.CompactRow.uncorrected` deduces the regular
transformation law for the supplementary row. On the translation-invariant
regular set the compact modification gives
\[
  S(f,p)=\widehat S(f,p)-\operatorname{ev}_p(\theta_M f).
\]
The compact row transforms by the inverse character by `translates`.
The correction lies in the full central orbital image and satisfies the
same law by `FullCentre.equivariant`. Subtraction proves the assertion.

`SupplementaryDatum.elliptic_construction` applies `germsOn_of_matching`
and `ellipticAt` with this law and the bound from `CompactRow.bounded`.
The local datum is identified with a member of the elliptic family in
the comparison inputs. The theorem gives ellipticity of the localization
and a unique map on `G.zeroTests T` to the full central image with
vanishing constant terms for the Levis in `des`. Its stable pairing is the
sum of the supplementary values on the corresponding height slices, for
every stable geometric argument. Adding the correction gives a compact
map with the modified regular values and the sum of the two pairings
on all such arguments, as in (3.9).

The matched equations, induction and germ data, compact modification
with its lower vanishing laws, projected compact row, central image of
the correction, height section, and descent family are inputs. In
particular the theorem does not assert that a supplied family exhausts
the proper Levis. `SupplementaryDatum.nonelliptic_map` treats the other
localization case separately.

In `uncorrected` and `elliptic_construction` the chart hypothesis
`H.HeightComparison D` allows a finite set of full heights modulo the
kernel on each projected slice. Both the correction and the map obtained
by subtraction use the same full central orbital image.
