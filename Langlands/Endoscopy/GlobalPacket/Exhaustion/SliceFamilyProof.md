# Proof of the existence of seminormed test families

`sliceFamily` uses the linear map $L$ from symmetric tests into adelic Haar $L^1$ furnished by integrability in the discrete datum. Its norm on a test is the integral of the pointwise norm. Indices consist of an admissible finite set containing the prescribed threshold, finite local tests and a Hecke bound. The union of the two required sets, zero local tests and the zero coefficient space at the initial finite level give one index.

For a fixed index let $W$ be `separatedAt` for its bound and finite weight. Take the submodule of symmetric tests at the given level and bound and intersect it with

$$ L^{-1}\big(\overline{L(\operatorname{span} W)}\big). $$

Equip this submodule with the seminorm induced by $L$. Its two maps are inclusions into the spaces of symmetric and level tests. By `LevelSlicesStatement` it contains $W$. The lemma `dense_pullback` proves density of the span of the preimage of $W\setminus\{0\}$ in the submodule. Removing zero leaves the span unchanged, and approximants in the image under $L$ lift to approximants in the induced seminorm.

Finally take an arbitrary symmetric test. Triviality of the central subgroup and twist gives separation at each finite place. `RestrictedHeckeStatement` then expands the test in the span of restricted products for a set enlarged by both required finite sets. For each such product `LevelSlicesStatement` gives a common bound, membership at the prescribed level and approximation by the corresponding separated tests. The approximation is precisely membership of its $L^1$ image in the closed span used above. The product thus belongs to the image of one of the parameter spaces, proving the algebraic spanning assertion.
