# Centralizer charts for an ordinary local family

`LocalLieFamily.OrdinaryChart U b X` relates the class sum of the embedded
Levi to the geometric character lattice at a chosen representative \(X\)
of the regular parameter \(b\). This construction is motivated by the
description of ordinary labels in Waldspurger, *Changement de caractéristique
et intégrales orbitales pondérées*, §7.1, pp. 1810–1811, and the passage to
rational classes in Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, §16, pp. 149–150.

The chart contains the full rational torus centralizer \(j:T\to M\) of
the base point \(U.y(b)\). A conjugator \(g\) over the separable closure
takes the vector to the pinned Cartan with the coordinates \(X\).
The induced isomorphism \(c:T_{F^s}\to T_{0,F^s}\) to the pinned torus
must satisfy the conjugation equation for the **same** \(g\). A torus
class map normalized by the evaluation cup supplies the index in
coinvariants and the inverse-character weight.

* `nonempty` uses `U.represents` to choose the Cartan and conjugator.
  Assuming `WeylUnitCentralizerStatement` for the pinned Levi, the full
  centralizer is the pinned torus after conjugation. `toralConjugation`
  descends the centralizer and identifies its geometric fibre, and
  `torusDuality` gives the class map.
* `characters` pulls the Levi weight coordinates back by \(c\).
  `geometric` transports the pinned root datum along \(c^{-1}\) and the
  inverse inner automorphism. `cocharacters` uses its perfect pairing to
  dualize the character coordinates over the integers. Testing against
  all characters proves `coroot`, and surjectivity of the Levi root
  indexing gives `coroots` for the entire subsystem.
* `pinned` converts the reflection and Galois compatibilities of the
  Levi into `PinnedChart`. The conjugation identity for tangent vectors
  commutes with extension of scalars. Thus `chart` applies
  `ConjugateToralChartStatement`, assumed at this pinning. At a tame lift
  with a prescribed label this yields `labelled`.
* Under `OrdinaryKernelStatement` and quasi-splitness of the Levi,
  `presents` and `presents_one` give the ordinary presentations of
  [OrdinaryMatching](OrdinaryMatching.md). The former assumes the
  indicated inverse character evaluates to the proposed common function
  in these coordinates. Neither establishes field independence of an
  orbital integral.
