# Proper representatives with an unframed global family

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.15.1,
pp. 85–86, divides by lattices and then by a residual action. These
constructions give a sufficient boundedness criterion for the residual
quotient to have a family on a proper scheme covering its geometric
objects over the algebraically closed coefficient field $\Omega$.

Use the loop presentation on the coordinate discs of a smooth separated
curve over a perfect field, with a reference Higgs object, the gerbe
presentation on the indicated open, regularity away from the marks and
sections on the punctures. The acting group and the smooth commutative
coefficient group satisfy the affineness and flatness hypotheses of the
loop comparison. Assume a rigidified representation at a mark, an affine
smooth local residual group acting on a scheme $Y$, and a homomorphism
into the represented framed Picard group. A `LoopQuotient` describes the
local reduction on points. After forgetting the frame, the homomorphism
on the projected loop classes must give the prescribed glued torsors up
to isomorphism.

* `LoopQuotient.rigidifiedRepresentatives` takes `LoopBounds`, a morphism
  from its local parameter scheme to $Y$ realizing the reduced local
  points, and an unframed Picard family realizing the global points up
  to isomorphism. By `framePresentationAt`, the associated quotient family
  has orbit presentations compatible with those same global torsors.
  The action formula `framingAction_apply` then allows the use of
  `LoopQuotient.representatives`.
* `LoopQuotient.properFamilyOfLocal` starts with a set of allowed loop
  translations, a local bound for its projection at each mark, and the
  morphism to $Y$ from the product of the local parameter schemes.
  The global family on a proper scheme must meet every Picard class after
  adjustment by one allowed translation. `LoopBounds.ofLocal` combines
  these data using the actual values of the global family. The preceding
  construction and `QuotientPoints.properFamily` give a covering family
  on a proper scheme.

The construction requires no global frame. Properness of the quotient
stack itself also involves stack geometry, including separatedness.
