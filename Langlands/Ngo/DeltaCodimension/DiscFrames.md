# Frames on a geometric disc

For the local calculations of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 5.7.2, the line bundle and the outer torsor can both be
trivialized on a disc over an algebraically closed field. Here the disc is
the spectrum of the power series ring with any map to the curve.

For `lineFrame`, take a framed open neighborhood of the closed point. Every
point specializes to the closed point, so the identity factors through the
neighborhood and the frame restricts along that factorization. This argument
works over any field.

For `torsorFrame`, choose a member of a trivializing étale cover of the disc
whose image contains the point defined by taking constant coefficients.
Algebraic closedness gives a rational point in that fibre. The constant
coefficient map is surjective and the power series ring is henselian, so
`exists_section_of_smooth_of_surjective` lifts this point to a section of the
cover member. Pull back its torsor frame along that section.
