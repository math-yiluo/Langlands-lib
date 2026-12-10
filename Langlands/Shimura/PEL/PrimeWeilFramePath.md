# Path transport of prime-adic Weil frames

Let \(S\) be a scheme, \(p\) a prime with every \(p^n\) invertible on
\(S\), and let \(s\colon\operatorname{Spec}\Omega\to S\) and
\(t\colon\operatorname{Spec}\Omega'\to S\) be geometric points. A path
\(\delta\) from \(s\) to \(t\) is an isomorphism of the finite étale fibre
functors at the two points. This module transports prime-adic Weil frames of
an abelian scheme \(A\) over \(S\) along such a path. It is the analogue at a
single prime \(p\) of `AwayFrame.pathEquiv` (module
`HarrisKottwitzPrimeLocalFramePath`). In that construction the twist and the
Tate module run over all retained places together.

## Tate modules and the twist

Throughout, the hypotheses `hs` and `ht` say that the fibres of every finite
étale cover at \(s\) and at \(t\) are finite, and `htor` is the statement
`TorsionFiniteEtaleStatement` that the torsion of an abelian scheme is finite
étale where the order is invertible; rational \(p\)-adic Tate transport
`Tate.PrimeAdic.rationalTransport` uses both.

`Tate.PrimeAdic.rationalTransport_rationalHomMap` proves that rational \(p\)-adic
Tate transport along \(\delta\) commutes with the map induced by a
rationalized homomorphism `Rationalization.Hom A B` between two abelian
schemes over \(S\). The Library's `Tate.PrimeAdic.rationalTransport_homMap`
(module `PrimeTraceBaseChange`) is the special case of an element of
\(\operatorname{End}^0(A)\); the general form is needed here for maps from
\(A\) to its dual. The proof is by
induction on tensors. A pure tensor \(q\otimes f\) acts as \(q\) times an
actual homomorphism \(f\), and for \(f\) the identity is the naturality
`Tate.PrimeAdic.rationalTransport_map`.

`TateTwist.Geometry.sectionPrimeEquiv s p` is the \(\mathbb Q_p\)-linear
equivalence between the rational \(p\)-adic twist of the ring of global
sections of \(\operatorname{Spec}\Omega\) and that of \(\Omega\), induced by
the canonical isomorphism `Scheme.ΓSpecIso`.
`TateTwist.Geometry.sectionPrimeTransport p δ` conjugates the roots-of-unity
transport `rationalPrimeTransport p δ` by these equivalences at \(s\) and at
\(t\). It assumes that every \(\mu_{p^n}\) is finite étale over \(S\). Both
come with `_apply` formulas.

## The Weil pairing

For the pairing and the frames, \(S\) is moreover quasi-separated. Fix the
data of the dual abelian scheme \(A^\vee\) as in
`dualAbelianSchemeFromEvaluation`: a dual scheme `hA` with its geometry
`geometryA`, a line bundle `MA` on the relative space and an evaluation
isomorphism `evaluationA` trivializing its tensor product with the Poincaré
family. These constructions also take the pullback and tensor coherence
statements `preservation`, `composition`, `unitCoherence`, `associativity`,
`comparison` and `symmetry`, the Picard-zero stability statement
`stability`, and the finite Weil transition compatibility `compatibility`.
The twist transport additionally assumes that each \(\mu_{p^n}\) is finite
étale over \(S\) (instance arguments `hμfin` and `hμet`).

- `primeTransportHom_primeWeilBilinearMap` concerns \(x\) in the integral
  \(p\)-adic Tate module of \(A\) at \(s\) and \(y\) in that of \(A^\vee\).
  Push the integral Weil pairing value \(e_s(x,y)\) to \(\Omega\) and apply
  the coefficient transport `primeTransportHom p δ`. The result is the pairing
  at \(t\) of the transported vectors, pushed to \(\Omega'\). The proof
  compares the two sides at each level \(p^n\) with
  `levelTransport_finiteWeilLevelBilinearMap`.
- `sectionPrimeTransport_primeRationalWeilBilinearMap` is the rational form:
  `sectionPrimeTransport p δ` carries \(e_s(x,y)\) to
  \(e_t(\delta x,\delta y)\), where \(\delta x\) denotes rational \(p\)-adic
  Tate transport. The proof checks this on pure tensors, rewrites the
  section-ring comparisons, and applies the integral statement.
- `sectionPrimeTransport_primeRationalWeilAlongHom0BilinearMap` proves the
  same identity for the form \((x,y)\mapsto e(x,\lambda y)\) of a
  rationalized homomorphism \(\lambda\colon A\to A^\vee\). It combines the
  rational statement with `Tate.PrimeAdic.rationalTransport_rationalHomMap` for
  \(\lambda\).

## The algebra action and frames

Let \(i\colon B\to\operatorname{End}^0(A)\) be a homomorphism of
\(\mathbb Q\)-algebras.
`rationalTransport_primeTateAlgebraAction` proves that rational \(p\)-adic
Tate transport commutes with the action of every element of
\(B\otimes_{\mathbb Q}\mathbb Q_p\) given by `primeTateAlgebraAction`. On a
pure tensor this is naturality for \(i(b)\) together with
\(\mathbb Q_p\)-linearity. `primeTateAlgebraTransport` is therefore a
\(B\otimes_{\mathbb Q}\mathbb Q_p\)-linear equivalence between the rational
Tate modules at \(s\) and at \(t\). `primeTateAlgebraTransport_apply` proves
that it agrees with rational \(p\)-adic Tate transport.

Let \(V\) be a \(B\)-module with a \(\mathbb Q\)-bilinear form \(\psi\) and
\(\lambda\) as above. A `PrimeWeilHom0Frame` at \(s\) is a
\(B\otimes_{\mathbb Q}\mathbb Q_p\)-linear isomorphism
\(\eta\colon\mathbb Q_p\otimes_{\mathbb Q}V\to V_pA_s\) for which some
\(\mathbb Q_p\)-linear isomorphism \(a\) from \(\mathbb Q_p\) to the twist
satisfies \(e_s(\eta x,\lambda\,\eta y)=a(\psi(x,y))\).
`PrimeWeilHom0Frame.pathEquiv` is the equivalence from frames at \(s\) to
frames at \(t\) given by `FormIso.transport` with
`primeTateAlgebraTransport` on the target and `sectionPrimeTransport` on the
value module. The identity required by `FormIso.transport` is
`sectionPrimeTransport_primeRationalWeilAlongHom0BilinearMap`. The scalar
\(a\) is carried along by composition with the twist transport and stays
existential. `PrimeWeilHom0Frame.pathEquiv_apply` proves that the transported
frame sends \(x\) to the rational \(p\)-adic Tate transport of \(\eta x\).

## References

- B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*,
  preliminary draft (2012), Chapter X §3, (10.25)–(10.30), printed
  pp. 150–152, registered as
  `edixhoven-vandergeer-moonen-abelian-varieties-draft`. There (10.25)–(10.26)
  treat finite étale covers, the fibre functor at a geometric point and its
  automorphisms, (10.29) the change of base point and (10.30)
  functoriality. This module uses these through the Library's fibre functors;
  an isomorphism of fibre functors is the input path \(\delta\).
- R. E. Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
  J. Amer. Math. Soc. **5** (1992), §5, printed pp. 390–391. Level
  structures there are \(K^p\)-orbits of similitude frames of the away-adelic
  Tate module that are invariant under the action of the fundamental group.
  This module is the corresponding transport of rational Weil-compatible
  frames at one prime \(p\) invertible on \(S\); it does not treat the
  away-adelic orbits themselves.
