# Stable component action on the unipotent basis

Arthur, *A stable trace formula II. Global descent formulas*, §1 p. 14,
uses the product of the rational points of the local component schemes
on the stable unipotent indices of the quasi-split descendant. This
module constructs the permutation action on `D.Δunip` using the linear
forms `D.stableUnip` from the coefficient basis of *A stable trace
formula I*, §7. It describes the dependence on test functions and on
the normalization of that basis.

For a component $k$, `TestAt` means that the function vanishes on every
other component. `componentValue` takes the function on $k$ and extends
it by zero outside the height domain. For a pair $a$ consisting of a
stable component tuple and realizing rational automorphisms, write
$A$ for its action on the point tuples. `StablePullback` relates two
tests carried by $k$ if their extended values satisfy $t(y)=f(Ay)$.

`StableCompatible` requires the following hypotheses.

* Each test agrees modulo `D.stablyNull` with a test carried by $k$.
* Such tests admit pullbacks in the same space by every realization.
* For geometrically inner automorphisms the pullback differs from the
  original test by a stably null function.
* Pullback preserves the normalized family in the dual sense. For each
  $a$ and $i$ there is a $b$ with $D_b(f)=D_i(t)$ for all these pullbacks.

The last condition concerns the actual normalized linear forms, including
nonorbital vectors. No factor is inserted in the pullback. These conditions
are hypotheses, including the compatibility with the height domain.

Stability of the forms and the first two hypotheses extend the uniqueness
test for $b$ to the whole test space. Injectivity of `D.stableUnip` then
gives uniqueness. Composing pullbacks yields the multiplication law, and
the geometric innerness of kernel elements makes them act trivially. Hence
`pairAction` factors through the component projection. Given its
surjectivity, `StableCompatible.action` is the resulting action of the
local product, with `action_projection` computing it from any realization.
Surjectivity follows from `LocalDescendant.stableProjection_surjective`
under the stated quasi-splitness and `StableAutomorphismStatement`.
