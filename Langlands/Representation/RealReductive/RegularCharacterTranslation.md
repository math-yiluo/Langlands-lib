# Translation of regular characters by central elements

`leftTranslateTestFunction` sends a test `f` to the test `g ↦ f(z⁻¹ g)` for `z ∈ ⁰G`. The translation is smooth, acts by a homeomorphism on `⁰G`, and preserves split-component equivariance because the split component is central for groups of inner type.

Suppose `π(z) = c · id`. Left invariance of Haar measure identifies the integrated operator for the translated test with `c` times that for the original test. Taking traces shows that the two functions `g ↦ Θ(zg)` and `g ↦ c Θ(g)` have equal integrals against all tests. These functions are locally integrable, and smooth compactly supported functions on `⁰G` extend to tests by `extendTestFunction_mem_testFunction`. Separation by these functions yields almost everywhere equality. Where `g` and `zg` are regular, continuity upgrades equality to pointwise equality on the regular open set when translation preserves regularity.

`regularCharacterFunction_mul_of_mem_center` applies this result to a central `z`. Its adjoint action is trivial, so left multiplication by `z` preserves the Weyl discriminant.
