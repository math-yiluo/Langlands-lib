# Evaluation of classical cohomology on étale objects

Let \(U\to X\) be an object of the small étale site of a complex scheme
locally of finite type. `sectionsOnEtaleObject` evaluates classical
direct image at \(U\), and `restrictToEtaleObject` restricts the coefficient
sheaf along the local homeomorphism \(U(\mathbf C)\to X(\mathbf C)\).
`sectionsOnEtaleObjectIso` identifies the evaluation with ordinary
sections of that restricted coefficient sheaf. The whole space
\(U(\mathbf C)\) gives the terminal object of its local-homeomorphism
site, which is taken by composition to the object \(U(\mathbf C)\to
X(\mathbf C)\).

Restriction is exact and preserves injectives, so restricting an
injective resolution computes ordinary cohomology of \(U(\mathbf C)\).
The derived composite comparison gives `cohomologyOnEtaleObjectIso`.
Exactness of evaluation on presheaves identifies the homology presheaf
of the direct-imaged resolution with those derived sections at every
object. The naturality equation uses the homology map of the termwise
restriction and the computation of derived natural transformations on
an injective resolution. In particular the maps of the homology presheaf
are the derived maps of restriction between the section functors.

This is the sectionwise cohomology construction in the classical-site
proof of Artin comparison. See J. S. Milne, *Étale Cohomology* (1980),
III §3, discussion after Lemma 3.14 and Lemma 3.15, printed pp. 118–119
(PDF pp. 132–133, `milne-1980-etale-cohomology`).

At the identity étale object the section functor is ordinary global
sections. For arbitrary objects the derived evaluation and the spatial
restriction maps form `derivedSectionsOnEtaleObjects`. The evaluation
isomorphisms are natural in the étale object, so this presheaf is
isomorphic to the presheaf homology before sheafification.
