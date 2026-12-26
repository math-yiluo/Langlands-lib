# Central characters and the local diagrams of VII.3.7

`DiagramCharacterStatement` isolates the character argument at the end
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.7, p. 794. It gives the two adelic restrictions in condition
(4) for the principal term and for a pair of parameters $Y\mapsto X$
at good level with corresponding classes at $V$ realizing $X$ on the
ambient side. The transfer assertion only needs the endoscopic parameter
to realize the omitted-place classes.

`CentreTest.connected` is the identity component of the full scheme
centralizer of a twisted semisimple point. At a completion, `value`
restricts the local component of $\omega$ along its inclusion, using
`Input.coord` to pass from rational points of the base change to points
over the completion. `Identifies` compares this restriction on the centre
with the character on the centre of the group associated to $X$.

The statement is conditional on the following data in `CharacterDiagrams`
and on the level coordinates of `OutsideChanges`.

* On quasi-split inner occurrences, $\chi$ is surjective as in VII.1.3(i),
  p. 756, and the ambient character is trivial. This branch also assumes
  the central comparison at rational points of VII.1.2.
* For each endoscopic occurrence the ambient character is trivial on
  the twisted centre, the consequence of I.2.7 used on p. 794.
* At every place the local class maps give the stated character
  comparison for a point in the class. When two points admit a diagram,
  `Toral` supplies reductivity of the connected centralizer and a maximal
  torus on whose rational points the character is trivial. This is the
  consequence of the diagram torus and [48], Lemma 4.4.C, used by MW.
  No distinguished torus or identification of the whole centralizers
  is required.
* Outside $V$, the charts satisfy the implication of VII.1.8(ii),
  p. 766. Integrality and the inertia test on the image yield a matching
  class with that image.

The deduction uses the containment of the full scheme centre in the
maximal torus, then local detection of adelic character restrictions.
