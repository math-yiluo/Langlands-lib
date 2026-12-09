# Evaluation of a transporter followed by reverse transport

A compatible frame consists of lifts of the same étale chart into two
transporter covers. Their images in the intermediate coefficient cover
agree. These lifts induce frames for the inverse images along the two
correspondence legs.

The composite of forward transport and weighted reverse transport evaluates
in these frames by the composite of the two module maps with the same
weight. The proof uses `sheafMap_sectionEvaluation` on the forward cover
and `reverseMap_sectionEvaluation` on the reverse cover. The inverse-image
evaluations use the comparison of inverse image with étale restriction.
The two middle evaluations agree by the frame condition, and evaluation
preserves composition and natural scalar multiplication.
