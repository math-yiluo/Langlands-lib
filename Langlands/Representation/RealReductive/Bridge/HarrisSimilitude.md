# The bridge between the Harris similitude group and its real reductive realization

Let `G` be the real points of the similitude group `D.rationalInvolution` attached to central simple unitary data `D` with Harris signature charts `C`. The Library describes `G` in two ways.

- `harrisSimilitude D C` makes `G` a linear real reductive group with a Cartan involution, a maximal compact subgroup `K` (`maximalCompact`), a split component `A_G` (`splitComponent`), a real Lie algebra `lieAlgebra` with exponential `exp`, the Harish-Chandra pair `harishChandraPair` and the exponential charts `expChartedSpace`.
- The Harris representation theory of `Langlands.Shimura.PEL.HarrisKottwitzRealTests` (`RealRepresentation D C`) uses the stabilizer `K∞ = D.archimedeanCentralizer C` of the Kottwitz homomorphism, the real Lie algebra `D.realLieAlgebra` with exponential `D.pointsExp C`, the pair `D.archimedeanPair C` and the smoothness predicate `IsSmoothReal`.

`HarrisSimilitudeBridgeStatement D C` is the conjunction of the four propositions below.
The surrounding comparisons in the Library include the following.

- `zeroGroup_eq_normOne` and `normOneZeroGroupEquiv` identify the norm-one group with `⁰G`. The split component is described by `mem_harrisSimilitude_splitComponent` and is central by `harrisSimilitude_splitComponent_le_center`. The product decomposition is given by `splitComponentProduct`.
- `harrisSimilitude_maximalCompact_le_normOne` and `normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne` compare the compact subgroups.
- `harrisSimilitudeRealLieEquiv` and `harrisSimilitudeComplexLieEquiv` identify the Lie algebras. The exponential, adjoint actions and tangent vectors are compared by `harrisSimilitude_exp_eq_pointsExp`, `harrisSimilitudeRealLieEquiv_realAdjoint`, `harrisSimilitudeComplexLieEquiv_complexAdjoint` and `harrisSimilitude_hasDerivAt_toUnits`.
- `contMDiff_of_isSmoothReal` compares smoothness in one direction, and `harrisSimilitudeTestFunction` gives the associated test function.
- `harrisHilbertRepresentation` realizes the Harris action on its Hilbert space. `isAdmissible_harrisStabilizer` transfers admissibility from `K` to `K∞`, and `finitePart_harrisSimilitude_eq` compares their finite parts under the split-centre character. `isTempered_map_normOneZeroGroupEquiv_iff` and `hasTraceOn_map_normOneZeroGroupEquiv_iff` compare temperedness and trace class on the norm-one slice.

## The group clause

`HarrisSimilitudeGroupBridge D C` states that `A_G ≤ K∞`, that every element of `K∞` is a product `a * c` with `a ∈ A_G` and `c ∈ K∞ ∩ K`, and that `K∞ ∩ K` has index one or two in `K`. The lower bound excludes an infinite index, for which Mathlib's `Subgroup.relIndex` is `0`.

Kottwitz describes `K∞` as the centralizer of the Shimura homomorphism and uses `A_G` for split-centre covariance (1992, §1, pp. 654–655 and §3, p. 658). The positive real scalars are central in `G`, so `A_G ≤ K∞`. On `K∞` the Cartan involution is `θ(g) = ν(g)⁻¹ g`, with `ν` the multiplier, and `ν` is positive on `K∞`. Thus `K∞ ∩ K = K∞ ∩ ker ν`. Dividing `k ∈ K∞` by the positive central scalar `√ν(k)` writes `k = a * c` with `a ∈ A_G` and `c ∈ K∞ ∩ K`. The multiplier maps `K ⊆ normOne σ` to `{±1}` with kernel `K ∩ ker ν`. This compact subgroup of `ker ν` contains its maximal compact subgroup `K∞ ∩ ker ν`, hence equals it. The two possible multiplier values bound the index. Under Harris's rank alternative (`3 ≤ n` or a real place besides the distinguished one) every multiplier is positive by `harrisRealGroup_multiplier_positive` and the index is one. A coset of multiplier `−1` can occur only for `n = 2` with a single real place.

## The Lie clause

`HarrisSimilitudeLieBridge D C` concerns the complex graph equivalence `eC = harrisSimilitudeComplexLieEquiv D C` from `D.complexLieAlgebra` to `(harrisSimilitude D C).complexLieAlgebra`. It states:

1. `eC` maps the real form `1 ⊗ D.realLieAlgebra` of `D.archimedeanPair C` onto the real form `1 ⊗ lieAlgebra` of `harishChandraPair`;
2. `x` lies in the complex Lie algebra `(D.archimedeanPair C).kAlgebra` of `K∞` exactly when `eC x = y + c ⊗ Y` with `y` in the complex Lie algebra `harishChandraPair.kAlgebra` of `K`, `c ∈ ℂ`, and `Y` a real Lie algebra element with `exp (t • Y) ∈ A_G` for every real `t`, that is, `𝔨∞,ℂ = 𝔨_ℂ + 𝔞_ℂ`;
3. for `k ∈ K∞ ∩ K`, `eC` intertwines the adjoint actions `ad k` of the two pairs;
4. a curve `γ` in `K∞ ∩ K` is tangent to `x` for `D.archimedeanPair C` exactly when it is tangent to `eC x` for `harishChandraPair`.

The product `K∞ = A_G · (K∞ ∩ K)` and openness of `K∞ ∩ K` in `K` give `Lie K∞ = 𝔞 ⊕ Lie K`. The two pairs differentiate the same curves of the same group, through the exponentials compared by `harrisSimilitude_exp_eq_pointsExp`. Items 3 and 4 identify their `(𝔤, K∞ ∩ K)`-module conditions.

## The function clause

`HarrisSimilitudeFunctionBridge D C` states that a function `G → ℂ` that is smooth (`ContMDiff … ∞`) for the exponential charts of `harrisSimilitude D C` satisfies `IsSmoothReal`. With `contMDiff_of_isSmoothReal`, `IsSmoothReal` is smoothness on the Lie group `G`.

## The representation clause

`HarrisSimilitudeRepresentationBridge D C` has three parts.

1. For a Hilbert representation of `G` on which `A_G` acts by a character, admissibility for `K∞` implies admissibility for `K`. The converse is `isAdmissible_harrisStabilizer`. The character extends each restricted `(K∞ ∩ K)`-type to `K∞ = A_G · (K∞ ∩ K)`, since `A_G ∩ K` is trivial. Every `K`-intertwiner for that type is an intertwiner for the extension.
2. A topologically irreducible Hilbert representation of `G` on a separable space that is admissible for `K` is isometrically equivalent, through a linear isometry of the spaces intertwining the actions, to the action of some `RealRepresentation D C`. The isometry moves the representation into the universe of the space of a `RealRepresentation`.
3. Let `P` be a `RealRepresentation D C` on which the positive split centre acts through a character. This means there is a homomorphism `ψ : positiveRealScalars →* ℂˣ` with `P.action (scalarPoint D.rationalInvolution r.val) x = (ψ r : ℂ) • x` for all positive real scalars `r` and vectors `x`. For `π = (harrisHilbertRepresentation D C P).toFrechet`, the Harish-Chandra space `harishChandraSpace (harrisSimilitude D C) π` consists of the `K∞`-finite vectors of `P`. The space carries actions `ρ` of `K` and `dπ` of `(harrisSimilitude D C).complexLieAlgebra` satisfying `IsHarishChandraModuleOf (harrisSimilitude D C) π ρ dπ`, and `dπ (eC z) x = P.lie z x` for every `z ∈ D.complexLieAlgebra` and every `x` in this space.

The split-centre character and `finitePart_harrisSimilitude_eq` identify the
`K∞`-finite vectors with the `K`-finite vectors. Part 1 gives admissibility for
`K`, so these vectors are smooth by the admissible finite-vector theorem
(Borel–Wallach 2000, 0.2.4, p. 3 and Knapp 1986, Proposition 8.5, p. 208).
The module conditions come from Borel–Wallach 2000, 0.2.5–0.2.6, pp. 3–4.
Along `1 ⊗ X`, `P.lie` is the derivative of
`t ↦ P.action (D.pointsExp C (t • X))`, and `harrisSimilitude_exp_eq_pointsExp`
identifies this curve with the exponential curve of `harrisSimilitude D C`.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, Invent. Math. 108 (1992), §1 and §3, pp. 654–659.
- A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive groups*, 2nd ed., 2000, 0.2.4–0.2.6, pp. 3–4.
- A. W. Knapp, *Representation theory of semisimple groups: an overview based on examples*, 1986, Proposition 8.5, p. 208.
