# Evaluation and interpolation on étale charts

`Langlands.Ngo.Hitchin.Wall.generic_smooth` proves membership in the
smooth cameral open at every generic point of the smooth parameter scheme.
It uses the degree and positive coefficient hypotheses through the
interpolation results `firstJet` and `pointEvaluation_proof`. This realizes
the use of first jets in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.7, especially Lemma 4.7.2.

Let $Z\to X$ be an étale chart with frames of the line and the twisting
torsor. The isomorphism `E.baseIso` identifies the pullback of the twisted
base bundle with the product of $Z$ and the split toral base $C$. Write $B$
for the scheme representing sections. Split evaluation on $B\times Z$ first
evaluates the universal section, then uses this identification and projects
to $C$.

For a rational point $x$ of $Z$, `fiber_iso` pastes pullback squares to
identify the fiber of the twisted bundle at the image of $x$ with $C$.
Evaluation in coordinates at $x$ is `pointEvaluation` followed by this
isomorphism. Smoothness and geometric irreducibility therefore follow from
the fixed-point evaluation theorem.

To prescribe a dual-number point of $C$, `exists_dualNumber_jet` supplies a
jet in $Z$ through $x$ whose composite into $X$ is a closed immersion. Pair
that jet with the prescribed value and apply the inverse chart to obtain a
section of the twisted bundle over this length-two test. `firstJet` extends
it to a global section. The representing isomorphism classifies this section
by a rational parameter. `constant_section` uses `evaluation_classify` to
show that evaluation along the constant parameter recovers the section on
any test. Combining the parameter with the original jet proves `Jets` in
the chart.

The composite $Z\to X\to\operatorname{Spec} k$ is smooth of relative
dimension one. Thus `smooth_split` applies in every such chart.
`mem_smoothCameralOpen_of_split` descends the resulting local smoothness and
proves that the entire fiber over the generic parameter lies in the smooth
locus of the universal projection.
