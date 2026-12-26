# A quotient with prescribed cuspidal factor

`StarTableQuotientStatement` concerns the positive entries of a normalized
Jacquet table for a Levi identified with a general linear group of positive
rank over a nonarchimedean local field times a residual group.
`StarTableQuotient.jacquet` takes the normalized Jacquet module of the given
smooth representation, and `StarTableQuotient.tensor` pulls an external tensor
back along the specified Levi isomorphism.

Suppose that the Jacquet module is admissible and the tensor of an irreducible
supercuspidal representation $\rho$ with the residual model of $a$ has a
strictly positive Jordan–Hölder multiplicity in it. Then there is a residual
class $b$ such that the Jacquet module surjects equivariantly onto the tensor
of $\rho$ with the model of $b$. Every multiplicity recorded for this latter
tensor is positive. The assertion allows $b$ to differ from $a$.

This is a derived step towards the passage from nonvanishing of a derivative
to an embedding in parabolic induction used in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix C, Lemma C.3.1, pp. 170–171.
The assertion here concerns only the Jacquet module.
