# Support of type-equivariant maps into compact induction

Module: `Langlands.Representation.Induction.CarayolSupport`, namespace
`Langlands.Induction.Carayol`.

## Setting

`G` is a topological group, `H` a subgroup of `G`, and `J ≤ H` an open compact subgroup. `ρ` is a
smooth representation of `J` on a finite-dimensional complex space `W`, and `Λ` is a
representation of `H`. The intended application is `H = E^×J` with `ρ` a maximal simple type,
as in Bushnell and Kutzko (*The admissible dual of GL(N) via compact open subgroups*, 1993,
(6.2.2), printed p. 203). The intertwining of a
representation of a subgroup is the Library's `Langlands.BushnellKutzko.Intertwines`
(module `Langlands.BushnellKutzko.RepresentationIntertwining`). `x` intertwines `ρ` with
itself when there is a nonzero map `ρ(x · x⁻¹) → ρ` equivariant for `x⁻¹Jx ∩ J`.

## Relation to the sources

Two hypotheses here concern the type `(J, ρ)`. Every `h ∈ H` normalizes `J` and carries `ρ` to
an equivalent representation, and every element of `G` intertwining `ρ` with itself lies in `H`.
A third hypothesis concerns `Λ`: the images of the `J`-maps `ρ → Λ|_J` span `Λ`, that is,
`typeSum` is surjective. When `Λ` is irreducible and contains `ρ`, the normalization hypothesis
gives this surjectivity (`typeSum_surjective`). The support lemma `eval_eq_zero_of_notMem`
derives from the second and third hypotheses that every `J`-map `ρ → c-Ind_H^G Λ` takes values
in functions supported in `H`.

The surjectivity of `typeSum` cannot be omitted. Take the discrete group `G = S₃`,
`H = J = A₃`, `ρ` a nontrivial character `χ` of `A₃`, and `Λ = χ⁻¹`. The abelian group `H`
normalizes `(J, ρ)`. A transposition `s` conjugates `χ` to `χ⁻¹ ≠ χ`, so the elements
intertwining `ρ` with itself are those of `H`. There is no nonzero `J`-map `ρ → Λ`. But the
functions `f_w` with `f_w(j) = 0` and `f_w(j s) = Λ(j) w` for `j ∈ A₃` form a `J`-map
`w ↦ f_w` from `ρ` to `c-Ind_H^G Λ`, and `f_1(s) = 1`.

The modules `Langlands.Representation.Induction.CarayolIrreducible` and `CarayolExhaustion`
apply the support lemma with `H` open and `Λ` a smooth irreducible representation of `H`
containing `ρ` with `typeSum` surjective. From it they deduce irreducibility of
`c-Ind_H^G Λ` and uniqueness of the inducing representation, and through irreducibility the
exhaustion statement. This support criterion is a sufficient criterion that the Library uses in
place of Carayol's. It is not the statement of Carayol's criterion.

H. Carayol, *Représentations cuspidales du groupe linéaire*, Ann. Sci. ÉNS (4) 17 (1984),
§1, Proposition 1.5, printed p. 195, works instead with an open subgroup `H` of `GL_n(F)`
containing the centre `Z`, with `H/Z` compact, and an irreducible smooth representation `σ`
of `H`. Part (1) says that if `σ` restricted to `H ∩ gHg⁻¹` and its conjugate `gσ` restricted
there have no common constituent for each `g ∉ H`, then `ind_H^G σ` is admissible, irreducible
and cuspidal. Part (2) is the corresponding disjointness test for inequivalence. In the proof of
(6.2.2), Bushnell and Kutzko compute that the `G`-intertwining of an irreducible representation
`Λ` of `E^×J` containing the maximal simple type is `E^×J`. They then apply Carayol's (1.5) for
irreducibility and supercuspidality. For uniqueness, let `Λ`, `Λ'` be two such representations
with equivalent compact inductions. Then `Λ` and `Λ'` agree on `F^×J` and intertwine in `G`, so
they are equivalent by their (6.1.2), printed p. 200.

## Contents

### Fixers and averaging

* `exists_openSubgroup_forall_mem_fixed`: a finite set of smooth vectors has a common open
  fixer. The proof is by induction on the finite set, intersecting open subgroups.
* `exists_openSubgroup_forall_apply_eq`: the image of a linear map from a finite-dimensional
  space into a smooth representation has a common open fixer. The proof applies the previous
  lemma to the images of a basis.
* `isOpen_ker`: the kernel of a smooth representation on a finite-dimensional space is open.
  It contains the common fixer of the whole space.
* `exists_average`: let `D` be a compact topological group, `α`, `β` representations of `D`, and
  `L` a linear map that is equivariant on an open subgroup `N`. Then there is an intertwiner
  `A : α → β` with two properties. Every `β`-stable submodule containing the image of `L`
  contains the image of `A`. And `P ∘ A = P ∘ L` for every intertwiner `P` out of `β` for which
  `P ∘ L` is already equivariant. `A` is the Library's average over the finite quotient `D ⧸ N`,
  `Langlands.FiniteQuotientAveraging.averageMap`, which needs no normality of `N`. The second
  property comes from `average_comp_left` and `average_intertwiningMap`.

### Direct sums of copies of the type

* `finsupp_apply_apply`, `finsupp_eq_one`: coordinates of Mathlib's representation
  `Representation.finsupp` on finitely supported families.
* `TypeMaps hJH ρ Λ`: the `J`-equivariant maps `ρ → Λ|_J`.
* `typeSum`: the sum map `(TypeMaps →₀ W) → V`, `(w_φ) ↦ ∑ φ(w_φ)`. `typeSum_single` and
  `typeSum_finsupp` show that it is `J`-equivariant.
* `apply_mem_range_typeSum`: assume every `h ∈ H` normalizes `J` and carries `ρ` to an
  equivalent representation, i.e. there is a linear automorphism `T` of `W` with
  `T ∘ ρ(j) = ρ(h j h⁻¹) ∘ T`. Then for a `J`-map `φ` the vector `Λ(h) φ(w)` lies in the range of
  `typeSum`, as the value at `T w` of the `J`-map `Λ(h) ∘ φ ∘ T⁻¹`.
* `typeSum_surjective`: under the same hypothesis, if `Λ` is irreducible and some `J`-map
  `ρ → Λ` is nonzero, then `typeSum` is surjective. The range of `typeSum` is then a nonzero
  `H`-stable subspace of `Λ`.

### The support lemma

* `continuous_intertwiningDomainConj`, `continuous_intertwiningDomainIncl`,
  `isOpen_intertwiningDomain`: the topological facts about `x⁻¹K₁x ∩ K₂` that the proof needs.
* `eval_eq_zero_of_notMem`: suppose every element of `G` intertwining `ρ` with itself lies in
  `H`, and `typeSum` is surjective. Let `Φ : ρ → (c-Ind_H^G Λ)|_J` be `J`-equivariant (compact
  induction is the Library's `Langlands.Induction.compactInduced`). Then every value `Φ w`
  vanishes at each `y ∉ H`.

  The proof argues by contradiction: suppose `Φ(w)(y) ≠ 0`. Put `x = y⁻¹` and
  `D = x⁻¹Jx ∩ J = yJy⁻¹ ∩ J`, a compact open subgroup. Then `A(u) = Φ(u)(y)` intertwines
  `ρ(x · x⁻¹)` with `Λ` on `D`. This uses the right-translation formula
  `Φ(ρ(x d x⁻¹) u)(y) = Φ(u)(d y)` and the covariance of `Φ(u)` under `d ∈ J ⊆ H`. Choose a
  linear right inverse `s` of `typeSum`. Then `L = s ∘ A` is equivariant on the open subgroup of
  `D` where both `ρ(x · x⁻¹)` and `ρ` act trivially. Averaging (`exists_average`) gives an
  intertwiner `B` into the direct sum with `typeSum ∘ B = A`, so `B(w) ≠ 0`. Some coordinate
  `φ` of `B(w)` is nonzero, and `u ↦ B(u)(φ)` is then a nonzero element of `I_x(ρ, ρ)`. So `x`
  intertwines `ρ`, hence `x ∈ H` and `y ∈ H`.
* `eq_unitFunction`: under the same hypotheses, with `H` open and `Λ` smooth, `Φ w` is the unit
  function (`Langlands.Induction.unitFunction`) of its value at `1`. On `H` this is covariance,
  and off `H` both sides vanish by the support lemma.
