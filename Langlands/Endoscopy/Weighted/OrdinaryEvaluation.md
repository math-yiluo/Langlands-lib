# Ordinary weights in a toral chart

`LocalLieFamily.OrdinaryChart.Evaluates A w χ` expresses the character
condition on the rational classes of a single regular parameter. A fixed
dual point \(\kappa\) gives \(w\) by the class weight of
[OrdinaryChart](OrdinaryChart.md), and its inverse on the integral
cocharacters transported by the chart gives \(\chi\).
This packages the transporter convention of Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, §16.1, p. 150,
in the coordinates used for [OrdinaryMatching](OrdinaryMatching.md).
The two appearances of the inverse agree. A positive lift of the index
is evaluated by \(\kappa^{-1}\).

`evaluates_one` uses the identity dual point. `Evaluates.unique` proves
uniqueness of \(w\) for a fixed chart and \(\chi\). Surjectivity of the
cocharacter coordinates and extensionality give equality of the two
inverse dual points, hence equality of the weights.
`Evaluates.presents` uses the chart conjugation and ordinary kernel
statements for a quasi-split Levi to restrict the evaluation rule to
lifts in the Levi coroot lattice. It requires a graded label for the
chosen lift. This result does not assert existence of a common weight
for varying charts.
