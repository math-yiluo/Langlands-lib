# The fundamental lemma as a twisted matching at exact regular norms

Let `F` and `E` be `p`-adic fields (`PadicField`) with `E` an `F`-algebra compatible with `ℚ_p`.
Let `σ` be an `F`-automorphism of `E` that makes `E` cyclic of degree `l` over `F`
(`IsCyclicAlgebra`), and assume `E` and `F` have the same ramification index for their canonical
topological data. Each field carries its canonical topology, and `GL_{r+1}` carries the induced
topology and the Borel σ-algebra.

## Topology

- `PadicField.padicTowerModuleTopology` gives `E` the `F`-module topology.
- `continuous_padicField_algebraMap`: `F → E` is continuous.
- `padicField_generalLinear_secondCountable`: `GL_m` of a `p`-adic field is second countable. The
  field is a finite-dimensional `ℚ_p`-space with the module topology, hence homeomorphic to a
  power of `ℚ_p`. `GL_m` embeds into the product of matrices with opposite matrices
  (`Units.isEmbedding_embedProduct`).

## The centralizer isomorphism

`padicExactNormCentralizerEquiv F E σ hσ hx hn`: for regular semisimple `x ∈ GL_{r+1}(F)` and
`δ ∈ GL_{r+1}(E)` whose ordered `σ`-norm is `x`, scalar extension from the centralizer of `x` onto
the `σ`-twisted centralizer of `δ`, as an isomorphism of topological groups. It is the Library's
`exactNormGLCentralizerEquiv` (module `ExactNormTwistedMatching`) with the facts above
(`padicExactNormCentralizerEquiv_apply_val`).

## The matching

`fundamentalLemma_twistedMatchingVia`: let `b` be an unramified base change homomorphism of
degree `l` from the spherical Hecke algebra of `GL_{r+1}(E)` to that of `GL_{r+1}(F)`
(`IsUnramifiedBaseChangeHom`) and `φ` a spherical function on `GL_{r+1}(E)`. Let
`x ∈ GL_{r+1}(F)` be regular semisimple and `δ ∈ GL_{r+1}(E)` with exact norm: the ordered
`σ`-norm of `δ` is `x`. Then `b φ` and `φ` match at `x` and `δ` (`TwistedMatchingVia`, module
`TwistedMatchingVia`). The matching is for the normalized spherical Haar measures
`sphericalHaar F r` and `sphericalHaar E r`, through `padicExactNormCentralizerEquiv`.

Proof. The fundamental lemma (`fundamentalLemma`, the statement of Henniart–Lemaire, *Changement
de base et induction automorphe pour GL_n en caractéristique non nulle*, 2011, §I.6.6, Théorème,
printed p. 47) gives `AreConcordant σ l (sphericalHaar F r) (sphericalHaar E r) φ (b φ)`. At the
associated pair `(δ, x)` (conjugator `1`) this is concordance at `(δ, x)`. The hypotheses of
`twistedMatchingVia_of_concordAt` hold:

- the fixed points of `σ` are the scalars and `σ^l = 1` (the definition of `IsCyclicAlgebra` and
  `IsCyclicAlgebra.pow_eq_one`);
- the conjugacy orbit map of `x` is a closed embedding (`isClosedEmbedding_glOrbit`);
- the `σ`-twisted orbit map of `δ` is a closed embedding
  (`isClosedEmbedding_twistedOrbitFunction_of_isNormAssociated`);
- spherical functions are locally constant with compact support.

## Sources

The concordance is Henniart–Lemaire (2011), §I.6.6, through the Library's `fundamentalLemma`.
The module follows no specific published proof. It restates that concordance at exact norms in the
form of `TwistedMatchingVia`.
