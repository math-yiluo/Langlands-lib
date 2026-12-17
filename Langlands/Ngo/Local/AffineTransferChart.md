# Transfer on affine points of a specialized root realization

`AffineChart.pointIso_transfer` combines the comparison in a common frame
with restriction to all algebras over an affine parameter. It gives the
point formula for the morphism `HasTransfer.atParameter` used on the disc
in Ngô §3.11. The source parameter is obtained by composing the endoscopic
parameter with inclusion of the ambient invariants. The hypothesis that
the chosen ring map describes the endoscopic parameter in this frame gives
the corresponding identification `ambient_spec` on the ambient side.

For a test algebra, the two ways of composing its structure morphism with
the two parameters give canonically identified tests. The identity on the
spectrum induces this identification, and the pullback adjunction is
compatible with it by `baseChangePointsEquiv_base_comp`. Applying
`MatchesTransfer.chart` then gives `inChart_transfer`. The identification
of global functions with the test algebra commutes with the change of
base, since both horizontal maps on functions are identities. Naturality
of `transferRoot` finishes the comparison.
