# Transport of class functions from `GL_n(F)` to the units of a division algebra

Let `D` be a central division algebra over a field `F` with reduced degree `n`
(`hn : reducedDegree F D = n`). A unit `g'` of `D` is *regular* (`IsRegular F D g'`) if its
reduced characteristic polynomial is separable. An element `γ` of `GL_n(F)` *corresponds* to
`g'` (`Corresponds F D γ g'`) if `γ` is regular elliptic, `g'` is regular, and the characteristic
polynomial of `γ` is the reduced characteristic polynomial of `g'`.

## The transport

- `exists_corresponds_of_reducedDegree_eq`: every regular unit has a corresponding element of
  `GL_n(F)`. This is `exists_corresponds` with `n` replaced by the reduced degree.
- `divisionTransport hn Λ` is defined for a function `Λ : GL_n(F) → ℂ`. At a regular unit `g'` it
  takes the value of `Λ` at a chosen corresponding element. At a unit that is not regular it
  is `0`.
- `divisionTransport_of_not_isRegular` records the value `0` at units that are not regular.
- `divisionTransport_eq`: if `Λ` is invariant under conjugation, the transport takes the value
  `Λ(γ)` at every regular `g'` corresponding to `γ`. The chosen correspondent and `γ` have the
  same characteristic polynomial and are both regular, so they are conjugate
  (`exists_conj_of_regular_coefficients_eq`).
- `divisionTransport_conj`: for conjugation-invariant `Λ`, the transport is invariant under
  conjugation in `Dˣ`. Conjugation preserves regularity and correspondence
  (`IsRegular.conjugate`, `Corresponds.conjugate_division`).
- `divisionTransport_scalar_mul` (characteristic zero): suppose `Λ(a γ) = c(a) Λ(γ)` for the
  scalar matrices `a ∈ Fˣ` and some function `c`. Then the transport satisfies
  `divisionTransport (a g') = c(a) · divisionTransport g'` with `a` embedded in `Dˣ` by
  `Units.map (algebraMap F D)`. If `γ` corresponds to `g'`, then `a γ` corresponds to `a g'`
  (`Corresponds.scalar_mul`). Multiplication by a scalar preserves regularity in both
  directions (`IsRegular.scalar_mul`).

The construction is the transport of the regular elliptic set of `GL_n(F)` to the regular units
of `Dˣ` by characteristic polynomials. This is the correspondence used in the local
Jacquet–Langlands relation (`IsJacquetLanglandsPair`). `transportedEllipticCharacter` in
`Langlands.JacquetLanglands.TransportedEllipticCharacter` is the analogous transport for functions
defined on the regular elliptic set. The transport here is defined on all of `Dˣ` and is extended
by zero.

## Valuations of reduced norms

Now let `F` be a nonarchimedean local field.

- `reducedCharpoly_coeff_zero_ne_zero`: the constant coefficient `β(g')` of the reduced
  characteristic polynomial of a unit is nonzero. Up to sign it is a power of the reduced norm,
  which is multiplicative and sends `g'` and `g'⁻¹` to inverse values.
- `isCompact_fieldOrderUnits_abs_le`: the set of `a ∈ Fˣ` with `|ord(a)| ≤ N` is compact. It is
  the finite union of the translates `ϖ^j O_F^×`, `|j| ≤ N`, of the compact unit group.
- `fieldOrderUnits_neg_one`: `ord(-1) = 0`.
- `reducedConstantOrder F D g'` is `ord(β(g'))`. By `isLocallyConstant_reducedConstantOrder` it
  is locally constant on `Dˣ` (with the module topology on `D`), since the coefficients of the
  reduced characteristic polynomial are continuous.
- `reducedConstantOrder_relation`: if the reduced characteristic polynomial of `a g'` is the
  characteristic polynomial of `c ∈ GL_n(F)`, then `n · ord(a) + ord(β(g')) = ord(det c)`. To see
  this, compare constant coefficients. The reduced characteristic polynomial of `a g'` is
  `aⁿ P(X / a)`, with `P` that of `g'`, so its constant coefficient is `aⁿ β(g')`
  (`reducedCharpoly_smul`). The constant coefficient of `charpoly c` is `(-1)ⁿ det c`.

## Local constancy

`isLocallyConstant_divisionTransport` (characteristic zero, `D` with its module topology).
Let `Λ` satisfy the following:

- it is invariant under conjugation;
- it is constant on a neighbourhood of every regular elliptic element;
- there is a compact set `C` of regular elliptic elements such that, whenever `Λ(γ) ≠ 0` at a
  regular elliptic `γ`, some scalar multiple `a γ` has the characteristic polynomial of some
  `c ∈ C`.

Then `divisionTransport hn Λ` is locally constant on `Dˣ`.

*At a regular unit `g₀`.* Let `γ₀` correspond to `g₀`. By `exists_local_regularCorrespondent`,
there is an open set `U ∋ g₀` of regular units with a continuous choice `s` of corresponding
elements, `s(g₀) = γ₀`. Take an open `V ∋ γ₀` on which `Λ` is constant. On the open set of
`g ∈ U` with `s(g) ∈ V`, the transport equals `Λ(s(g)) = Λ(γ₀)` by `divisionTransport_eq`.

*At a unit `g₀` that is not regular.* The transport vanishes at `g₀`. It also vanishes on a
neighbourhood of `g₀`:

1. `ord(det)` is continuous into the discrete group `ℤ`, so it takes finitely many values on
   `C`; let `M` bound their absolute values. Put `N = M + |ord β(g₀)|`, and let `B` be the
   compact set `{a : |ord a| ≤ N}`.
2. The set of triples `(g, a, c)` such that the reduced characteristic polynomial of `a g` is
   the characteristic polynomial of `c` is closed. It is an intersection of coefficientwise
   equalities of continuous functions.
3. No `(a, c) ∈ B × C` satisfies this with `g = g₀`. Otherwise `a g₀` would be regular, since
   `c` is regular, and then so would `g₀`. By the tube lemma for the compact set `B × C`
   (`IsCompact.eventually_forall_of_forall_eventually`), the same holds for all `g` near
   `g₀`. Also `ord β(g) = ord β(g₀)` near `g₀`.
4. Suppose that for such a `g` the transport is nonzero. Then `g` is regular, with a
   correspondent `γ` such that `Λ(γ) ≠ 0`. This gives `a ∈ Fˣ` and `c ∈ C` such that the reduced
   characteristic polynomial of `a g` is `charpoly c`. By `reducedConstantOrder_relation`,
   `n · ord(a) = ord(det c) − ord β(g₀)`, so `|ord a| ≤ N` because `n ≥ 1`. Then `(a, c) ∈ B × C`,
   which contradicts step 3.

## A uniform level

Let `D` be finite-dimensional over the local field `F` and carry its module topology.

- `exists_scalar_mul_mem_divisionDeterminantWindow`: every unit `g` has a scalar multiple in
  `divisionDeterminantWindow F D`. This is the set where the order of the norm of left
  multiplication lies in `[0, d)`, with `d = finrank F D`. A scalar `a` multiplies this order by
  adding `d · ord(a)` (`divisionNormOrder_scalar`). Take `a = ϖ^m` with `m` chosen as in
  Euclidean division.
- `exists_isOpen_normal_rightInvariant` (`D` central): let `f : Dˣ → ℂ` be locally constant
  with `f(a g) = c(a) f(g)` for the scalars `a` and some function `c`, and let `N` be a
  neighbourhood of `1`. Then there is an open normal subgroup `U ⊆ N` such that
  `f(g u) = f(g)` for all `g` and all `u ∈ U`.

  Proof. The window is compact (`isCompact_divisionDeterminantWindow`). By
  `Langlands.Induction.exists_nhds_one_eq_on_isCompact`, there is a neighbourhood `U₁` of `1`
  such that `f(g u) = f(g)` for `g` in the window and `u ∈ U₁`. By van Dantzig's theorem
  (`LocallyProfiniteProof.vanDantzig`), there is a compact open subgroup `K ⊆ U₁ ∩ N`. Its normal
  core `compactCentralNormalCore K` is open because `Dˣ / Z(Dˣ)` is compact
  (`compactSpace_divisionCentralQuotient`). For arbitrary `g`, write `g = a⁻¹ (a g)` with `a g`
  in the window. The covariance of `f` under scalars then moves the identity
  `f(a g u) = f(a g)` back to `f(g u) = f(g)`.
