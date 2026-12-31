# Transporting the twisted direction

The twisted alcove condition uses the difference of the inverse images of
the two base positions. `Chart.Lifts.negative_of_twisted` checks the sign
condition for the image alcove at the image position. Given a negative
occurring root there, take the opposite root and transport it by the inverse
lift via `Transport.Sends.exists_root`. It is nonconstant since its value
increases from the base vertex to the base alcove point. Subtracting the
two transported differences gives positivity on the inverse base direction.
The twisted alcove hypothesis now gives positivity on the original alcove
direction and hence negativity of the given root on the image direction.

A lift preserves incidence by carrying the segment and mapping walls to
walls in both directions. The aligned comparison `heightVector_grade_move`
therefore applies after conjugation of the twisted alcove fixer. Conjugating
the resulting grade kernel element back by the inverse lift gives the
required element at the original position. This works for the full grade
kernel since the lift carries the depth and strict depth lattices.
