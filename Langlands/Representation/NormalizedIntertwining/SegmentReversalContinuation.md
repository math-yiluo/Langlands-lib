# Continuation of reversal in stages

The evaluation formula expresses simultaneous reversal in the compact picture
by evaluating the local reversed sections at the identity and then regrouping
their tensor. It follows from induction in stages and the shape identifications
for reversal within each segment. The local evaluations have fixed tensor
codomains as the parameters vary.

A finite tensor product of maps with entire coefficient expansions has such
an expansion on each fixed input tensor. The proof expands the coefficients
on each pure tensor by multilinearity and uses additivity and scalar
multiplication to cover all input tensors. These are the evaluation and
analytic ingredients in comparing the normalized operators for segment
reversal in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8.

The proof of `segmentReversal_value_eq` clears denominators and compares
the two numerators on sections whose compact restriction is fixed. The
common convergence chamber gives equality there. The identity theorem
for entire families extends that equality to all offsets, and cancelling
the denominators gives the formula at every common regular point.
