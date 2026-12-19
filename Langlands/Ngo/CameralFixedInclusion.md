# The comparison with the fixed group

Let $J^1$ represent twisted fixed families on the cameral cover and
let $J'\subset J^1$ be the open subgroup defined by the root condition.
Given any identification $d:M\simeq J'$, `Cameral.TwistedRoot.toFixed`
is the composite $M\to J'\to J^1$. The intended example is the
identification of the regular centralizer with $J'$ in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
Proposition 2.4.7, p. 36. The identification is an input here.

* `toFixed_eval` gives the evaluation formula over every test scheme.
  It follows by associativity from the definition of the evaluation
  transported by $d$.
* `toFixed_open` is the composition of an isomorphism and the open
  immersion of the root subgroup. Since the fixed group is smooth,
  `toFixed_neutral` applies `identifiesNeutral_of_open` to obtain the
  induced isomorphism for any models of the relative identity components
  (Corollary 2.4.8, p. 37).
* `toFixed_isIso` treats the regular semisimple restriction of
  Proposition 2.4.2, p. 33. Assume good characteristic for a reduced
  root datum with finite free lattices. Over any regular semisimple
  parameter, identify both pullbacks with the same cameral torus by
  `cameralRegularEvaluation`. The triangle with `toFixed` commutes
  after choosing a local label and lift, by naturality of base change
  on points and the evaluation formula. Descent along the torsor of
  pairs proves commutativity over the parameter scheme. Cancellation
  gives invertibility.
* `toFixed_transfer` proves the restriction formula in the proof of
  Proposition 2.5.1, pp. 37–38. Suppose both transfers are given by
  matching evaluations in common frames. Then the two composites
  $\nu^*M\to J_H^1$ agree over the whole endoscopic base. Indeed,
  evaluate the universal point at every further test and common frame.
  Naturality on points and the two transfer formulas give equal values.
  Injectivity of evaluation in auxiliary frames for the endoscopic
  fixed group gives the claimed equality.
