# Sections at closed places after geometric base change

Let $X$ be a smooth separated curve over a perfect field $k$, and put
$\Omega=\overline{k}$. Choose a finite set of closed places and formal
coordinates there. For a place $x$ the coefficient ring in the family disc
at the test $\operatorname{Spec}\Omega$ is
$R=\kappa(x)\otimes_k\Omega$. By `CurveFrame.splitCoeff` this is a finite
product of copies of $\Omega$ indexed by the $k$-embeddings of the residue
field into $\Omega$. This accounts for all branches of a place of arbitrary
degree.

* `closedPlaceReferenceSections` chooses a frame on each whole disc for the
  bundle of a reference Higgs pair in the given fibre, assuming the structure
  group is smooth and affine over the curve. Both properties persist under
  base change to the family. Apply `CurveFrame.split_section` to the bundle
  and the disc map, and use the pullback adjunction to get the required frame.
* `closedPlacePunctureSections` gives `PunctureSections` for the centralizer of
  the parameter. Here the image of the parameter away from the chosen places
  lies in the open of a `RegularTorusChart`, with the two surjectivity
  hypotheses of `isTorusAt` and finite free character lattice. Each puncture
  maps into this complement, so on each geometric Laurent branch the iterated
  pullback of the centralizer is a torus by the pullback comparison and the
  chart.

For the second assertion `splitPunctureSection` treats any fppf torsor over
$\operatorname{Spec} R((t))$ whose group pulls back to a torus along every
map from $\operatorname{Spec}\Omega((t))$. Given a finite product description
of $R$, number the factors, transport the diagonal algebra structure and
apply `CyclicDisc.punctured_bijective` to the component maps on Laurent
series. Reindexing gives the product of the Laurent fields on the original
index set. Its spectrum is the coproduct of the branch spectra. Use
`punctureSection` on each branch, pass to maps to the original torsor by
adjunction and assemble by the coproduct property. The composite with the
torsor projection is the splitting isomorphism on each summand, so composing
with the inverse gives a section over the entire puncture.
