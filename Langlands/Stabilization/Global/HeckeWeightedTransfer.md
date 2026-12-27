# Weighted transfer on adelic tests and the stable summand

Arthur, *The endoscopic classification of representations*, §3.2, p. 134, distinguishes the transfer, which uses auxiliary data, from its stable evaluation, which is independent of the choice. For the character twist compare *The invariant trace formula II. Global theory*, §4, pp. 516–518, especially Lemma 4.3. `HeckeWeightedTransferStatement` is an internal deduction for a map from a finer auxiliary group to another auxiliary group of the same realized datum. It relates the normalized local operators of `TransferSetup.WeightedPullback` to the weighted Hecke pullback used in the recursive calculation.

## Reading a tensor as a function

Fix the original central character and source levels. Let \(E,E'\) be the two sets of transfer data, \(m\) the auxiliary map, and \(P\) the weighted pullback. The hypotheses include `TransferData.Hypotheses` on both sides, the strongly regular comparison and `AuxiliaryComparison` for the normalized factors and orbital integrals.

A `HeckeAuxiliaryRead.Chart` identifies a Hecke group with the designated auxiliary component. It gives a surjective linear map `read` on the target restricted tensor product. Equivalent stable orbital data must give equal stable Hecke rows. At each point, elementary tensors on every sufficiently large stage must read as the product of their evaluations there. A stage uses one block for all infinite places, allowing an arbitrary joint test there. `Weight` gives a unitary adelic character trivial on rational points. Its `Factors` field asks that products of the block multipliers at a point give the character on all sufficiently large stages. These evaluation and character hypotheses are inputs.

Write \(A,B\) for the original and finer charts, \(p\) for the auxiliary map in their coordinates and \(\chi\) for the character. `coordinates` uses the compatibility of localization with group maps. `block` evaluates each local operator using the defining equations of \(P\). For every adelic target test \(g\), `evaluate` gives
\[
  B.\mathrm{read}(P_{\mathbb A}g)(x)=
     \chi(x)\,A.\mathrm{read}(g)(p(x)).
\]
Here \(P_{\mathbb A}\) is the map `adelic` of `AuxiliaryComparison.target`. The general lemma `product_map` checks equality of the two linear functionals on elementary tensors. It takes the union of the bounds for both test evaluations, the character product and preservation of the reference vectors. On any larger stage the local maps act block by block and the product of the multipliers separates from the product of the old evaluations. Cofinality proves equality everywhere.

By surjectivity the formula places the weighted pullback of every original Hecke function in the finer Hecke space. This constructs `twist`. At a point where the character differs from one and the original value is nonzero, `changed` distinguishes the resulting test from unweighted pullback.

## Stable evaluation

Assume the ordinary inputs on both diagrams and quasisplitness at the finer site. For the given nonnegative radius, `HeckeDiagram.Change` on the constructed twist compares ordinary spectral occurrences and operators, proper classes, coefficients and descendant rows recursively. These identifications are hypotheses.

Every source test has a transfer by `TransferData.exists_transfer`. For each such transfer, the adelic comparison transports it to the finer datum, reindexing the source to the new exceptional set. Any other finer transfer of that source is stably equivalent by `TransferData.unique`. The chart and stability of the finer residual identify their values. The formula for `pull` and the recursive comparison `HeckeDiagram.transport` then identify this common value with the original residual. Thus the stable summand agrees for arbitrary representatives under the stated comparison hypotheses.
