# Growth of normalized sections and their right derivatives

`HasCoverInducedSectionDerivativeGrowth` requires a polynomial bound in the
algebraic scale for each iterated right derivative of a normalized section.
`sectionRightWord_eq_sum_left` expands a right direction at each point
in the conjugate of a fixed real Lie basis. Each term becomes a shorter
right word applied to a left Lie derivative of the section. The adjoint
estimate bounds the norm of each coefficient by a constant times the
square of the algebraic scale.

For minimal induction, the base estimate follows by evaluating the compact
action on the section's compact restriction. Its growth exponent applies
to every section at the given parameter. Adding two to the exponent for each
letter of the word gives the required bounds. These bounds supply the
domination used when differentiating integrated Schwartz actions.
