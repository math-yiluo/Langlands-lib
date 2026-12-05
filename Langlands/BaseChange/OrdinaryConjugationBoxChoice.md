# Conjugation boxes at a regular torus point

Let `F` be a nonarchimedean local field, `T` a rational maximal torus of
`GL_n(F)` and `t₀` a regular point of `T`. Fix Haar measures `μ` on `GL_n(F)`
and `μ_T` on `T`, a quotient measure `ν` on `T \ GL_n(F)` compatible with them,
a locally constant character `ω` of `GL_n(F)` and an open neighbourhood `U` of
`t₀`.

`exists_conjugationBox_neighbourhood` gives a compact open subgroup `K` of
`GL_n(F)` on which `ω` is trivial and an open neighbourhood `W` of `t₀` in the
regular points of `T` with these properties.

1. `W` meets each conjugacy class of `GL_n(F)` at most once.
2. The absolute Weyl discriminant is constant on `W`.
3. All conjugates `k⁻¹ t k` with `k ∈ K` and `t ∈ W` lie in `U`.
4. For every open `B ⊆ W`, the set of such conjugates with `t ∈ B` is open, and
   its `μ`-measure is
   `|D(t₀)| · (μ(K) / μ_T(T ∩ K)) · μ_T(B)`.

## Proof

Property 1 holds on the torus slice of `OrdinaryWeylTorusSlice`. The Library's
`ordinaryWeylHaarLocalPushforwards` supplies a Weyl chart at the point `(1, t₀)`
of `T \ GL_n(F) × T_reg`. The chart contains a product of a neighbourhood `u`
of the base coset and a neighbourhood `v` of `t₀`. The Library's
`isLocallyConstant_discriminantWeight` makes the discriminant weight constant
near `t₀`. Continuity of `(k, t) ↦ k⁻¹ t k` at `(1, t₀)` gives neighbourhoods
`u'` of `1` and `v'` of `t₀` whose conjugates lie in `U`. Take `K` inside the
kernel of `ω`, inside `u'` and inside the inverse image of `u`. Such a subgroup
exists by the Library's `LocalFieldTopology.generalLinear_compactOpen`. Then
take `W` as the intersection of the slice, the constant-weight set, `v` and `v'`.
Property 4 is `measure_conjugationBox` of `OrdinaryWeylOrbitBox`.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, §3.11 (printed pp. 144–146), derive the identity of character values
on the regular elliptic set from the lift relation by the Weyl integration
formula and the transfer of regular test functions. These boxes implement a
localized version of that argument: `CyclicInductionLocalizedTests` builds
matched tests concentrated near one regular elliptic element and its Galois
conjugates from them. Properties 1, 2 and 4 make the orbital integrals and the
integral of such a test explicit, which is what the Weyl integration formula
provides in the source.
