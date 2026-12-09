# Splitting a Haar measure on the adeles at one finite place

The module `Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting` proves two facts about
the adeles \(\mathbb A_K\) of a number field \(K\) that are used to split a Jacquet integral at one
finite place.

1. For a finite place \(v\), every adele \(x\) is the sum of the adele \(x - x_v\), whose component
   at \(v\) is \(0\), and of the adele \(x_v\) supported at \(v\). This decomposition splits an
   additive Haar measure \(\mu\) on \(\mathbb A_K\) into a Haar measure on the adeles with
   component \(0\) at \(v\) and a Haar measure on \(K_v\). Consequently, for a function \(G\) of a
   family \(Y = (Y_i)_{i \in I}\) of adeles (\(I\) finite) that does not change when an adele
   supported at \(v\) is added to each coordinate, and for any function \(h\) of the components
   \(Y_v = (Y_{i,v})_i\),
   \[
   \int G(Y)\, h(Y_v)\, d\mu^I(Y)
     = \Bigl(\int G(Y)\, 1_{\mathcal O_v^I}(Y_v)\, d\mu^I(Y)\Bigr) \int h\, d\mu_v^I,
   \]
   where \(\mu_v\) is a Haar measure on \(K_v\) with \(\mu_v(\mathcal O_v) = 1\).
2. A continuous additive character \(\psi\) of \(\mathbb A_K\) is trivial on \(\mathcal O_v\),
   embedded at \(v\), for all but finitely many places \(v\).

Both are standard facts of the harmonic analysis on adeles (Tate's thesis, in Cassels and
Fröhlich, *Algebraic Number Theory*, 1967, ch. XV: the Haar measure on \(\mathbb A_K\) is a
restricted product of local Haar measures, and a character of \(\mathbb A_K\) is trivial on
\(\mathcal O_v\) for almost all \(v\)). The Lean statements are the forms of these facts needed in
`KPThetaWhittakerPlaceSplittingProof`; the identity in 1 holds for Bochner's integral without any
integrability assumption.

Notation: `KTheory.NumberFieldPlace K` is the set of places of \(K\), `placeCompletion K v` the
completion \(K_v\), `kpNumberFieldIntegralRings v` the ring \(\mathcal O_v\) at a finite place (the
whole completion at an archimedean place), `kpAdeleEval v x` the component \(x_v\) of an adele and
`kpAdeleSingle v c` the adele with component \(c\) at \(v\) and \(0\) elsewhere. A finite place is
`Sum.inl v` for `v : HeightOneSpectrum (𝓞 K)`. `IsKPPlaceHaar v μv` (module
`KPLocalSphericalJacquetIntegral`) says that `μv` is an additive Haar measure on \(K_v\) with
`μv(𝒪_v) = 1`. The adeles carry the Borel \(\sigma\)-algebra.

## Definitions

- `kpAdeleAway v`: the additive subgroup of the adeles whose component at \(v\) is \(0\), the
  kernel of `kpAdeleEval v`.
- `kpAdelePlaceSplit I v`: the isomorphism of topological additive groups
  \(Y \mapsto (Y - Y_v, Y_v)\) from \(I \to \mathbb A_K\) onto
  \((I \to \texttt{kpAdeleAway } v) \times (I \to K_v)\), with inverse \((z, c) \mapsto z + c\)
  (\(c\) embedded at \(v\)).

## Results

- `continuous_kpAdeleEval`, `continuous_kpAdeleSingle`: the component at a place and the
  embedding of \(K_v\) at \(v\) are continuous; `isEmbedding_kpAdeleSingle`: the embedding is a
  topological embedding (it has the continuous left inverse `kpAdeleEval v`).
- `mem_kpAdeleAway_iff`, `isClosed_kpAdeleAway`, `sub_kpAdeleSingle_mem_kpAdeleAway`: membership
  in `kpAdeleAway v`, closedness, and \(x - x_v \in\) `kpAdeleAway v`.
- `kpAdelePlaceSplit_symm_apply`, `kpAdelePlaceSplit_apply_snd`: the inverse and the second
  component of the decomposition.
- `integral_mul_kpAdeleEval_eq`: the identity of 1 above, for an additive Haar measure `μ` on the
  adeles, a finite place `v`, `μv` with `IsKPPlaceHaar (Sum.inl v) μv`, a function `G` with
  `G (Y + fun i => kpAdeleSingle (Sum.inl v) (b i)) = G Y` for all `Y` and `b`, and any function
  `h`. All integrals are Bochner integrals of complex-valued functions.
- `circle_eq_one_of_forall_norm_pow_sub_one_lt`: an element \(z\) of the unit circle with
  \(\lvert z^m - 1\rvert < 1\) for every \(m \ge 0\) is \(1\) (the circle has no small subgroups).
- `finite_setOf_kpAdeleSingle_ne_one`: for a continuous additive character `ψ` of the adeles with
  values in the circle, the set of places `v` such that `ψ (kpAdeleSingle v x) ≠ 1` for some
  \(x \in \mathcal O_v\) is finite.

## Proof

`integral_mul_kpAdeleEval_eq`. The adeles are second countable and locally compact
(`adeles_secondCountableTopology`, `adeles_locallyCompactSpace`), and so is the closed subgroup
`kpAdeleAway v`; the completion \(K_v\) is second countable and Hausdorff, being embedded in the
adeles, and locally compact because \(\mathcal O_v\) is a compact open neighbourhood of \(0\). The
image of the product measure \(\mu^I\) under the homeomorphism `kpAdelePlaceSplit I v` is a
left-invariant measure on the product group, hence a constant multiple \(c\) of the product of a
Haar measure \(\nu_0\) on \(I \to\) `kpAdeleAway v` and of \(\mu_v^I\)
(`Measure.isAddLeftInvariant_eq_smul`). By the invariance of \(G\), \(G(Y) = G'(Y - Y_v)\),
where \(G'\) is the restriction of \(G\) to the families in `kpAdeleAway v`. Changing variables along the measurable
equivalence and applying `integral_prod_mul` gives, for every function \(\varphi\) of the
components at \(v\),
\(\int G(Y)\varphi(Y_v)\,d\mu^I = c \cdot \int G'\,d\nu_0 \cdot \int \varphi\, d\mu_v^I\). The case
\(\varphi = 1_{\mathcal O_v^I}\), whose integral is \(\mu_v(\mathcal O_v)^{|I|} = 1\), identifies
\(c \int G'\,d\nu_0\) with the first factor on the right.

`finite_setOf_kpAdeleSingle_ne_one`. The set \(N = \{z : \lvert z - 1\rvert < 1\}\) of the circle
is open and contains \(\psi(0) = 1\), so \(\psi^{-1}(N)\) is a neighbourhood of \(0\) in the
restricted product. By the description of the neighbourhoods of the restricted product
(`RestrictedProduct.nhds_eq_map_structureMap`) it contains the families that lie in
\(\mathcal O_w\) at every place and in given neighbourhoods of \(0\) at the places of a finite set
\(T\). For \(v \notin T\) and \(x \in \mathcal O_v\), every multiple \(m x\) lies in
\(\mathcal O_v\), so \(\psi(x)^m = \psi(m x) \in N\) for every \(m\), and
`circle_eq_one_of_forall_norm_pow_sub_one_lt` gives \(\psi(x) = 1\). Hence the set of the
statement is contained in \(T\).

`circle_eq_one_of_forall_norm_pow_sub_one_lt`. If \(z \neq 1\), each \(z^m\) has real part greater
than \(1/2\), so the real part of \(\sum_{m < N} z^m\) exceeds \(N/2\), while the geometric sum has
absolute value at most \(2 / \lvert z - 1\rvert\); this fails for large \(N\).
