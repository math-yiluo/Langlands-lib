# From the Jacquet diagrams to an actual table of powers

`StarPowerTableStatement` combines the comparisons needed for the
tempered derivatives used in the induction of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§§7.2–7.6 and Appendix C, especially Corollary C.4.2 and Theorems C.4.3–4.
The formulation on the degree restriction of a local system is internal.

Assume `StarPowerLemmas` and the Jacquet criterion, tempered input,
tempered pairing bijections and spectral comparison through the ambient
degree. Use a fixed coefficient field for the table and a fixed Weil
basis for the labels. On the bounded table assume a block trace catalog
and tempered block coordinates at each tempered key. The further
hypotheses in `StarPowerGeometry` are as follows.

* The Levi choices form a tower. The normalized Jacquet modules have
  finite composition series, the segment models are nonzero, and the
  ranks agree with the dimensions of the Weil classes.
* The component characters have the indicated restrictions. In the
  even orthogonal case the tempered keys in range have regular Haar
  measures and determinant actions.
* Each full lowering of a present block of length at least two is
  realized by a tempered good-parity key in the same family.
* For operators counting the actual multiplicities, each such shortening
  has a family of stable scalar data satisfying the scalar recursion and
  a bilinear Jacquet diagram at every occurrence vector. At a vanishing
  odd full power assume the previous derivative data and the induction
  restriction laws of `StarTableRestrictions`.

The conclusion gives a Jacquet table on the specified labels whose
operators count the actual multiplicities and which has `Previous`.
Divisibility outside the source packets is unnecessary. The geometric,
transfer and restriction hypotheses above remain inputs.
