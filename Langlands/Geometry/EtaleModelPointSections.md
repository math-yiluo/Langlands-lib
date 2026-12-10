# Point sections of pulled-back coefficient diagrams

For a point of a scheme over a coefficient model, sections with coefficients pulled back in two steps agree with sections of the model coefficients at the composite point. The natural isomorphism `modelPointSectionsIso` comes from the coefficient comparison for the commuting triangle, followed by global sections at the point.

An endomorphism fixing the point acts on both diagrams. Naturality of section pullback moves the triangle comparison across the pullback by the endomorphism. The pasting rule `projectionInverseImageIso_paste` then identifies the two composites stage by stage, giving `modelPointSectionsIso_equivariant`.
