# Local spherical functions at a split level

The module `Langlands.Shimura.PEL.RightFrame.KottwitzSplitLevelHecke` (namespace
`Langlands.Shimura.KottwitzUnramified`) relates spherical Hecke functions at one prime `p₀` to
the Hecke algebra of a global level that splits at `p₀`, and shows that such a function acts by
a scalar on the fixed vectors of a representation that factors as a tensor product.

## Setting

`A` is a finite-dimensional `ℚ`-algebra with an involution `τ`, `G(𝔸_f)` is
`τ.FiniteAdelicPoints`, `G(ℚ_{p₀})` is `τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))`
and `G(𝔸_f^{p₀})` is `τ.PrimeToPoints p₀`. The Library's
`τ.finiteAdelicPointsSplit p₀` identifies `G(𝔸_f)` with `G(ℚ_{p₀}) × G(𝔸_f^{p₀})`;
`localInclusion`, `awayInclusion` and `localSplit` (from the module
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction` and
`Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization`) are the two inclusions and the
splitting map. A level `J ⊆ G(𝔸_f)` splits as `J = L_p × K^{p₀}` (hypothesis `hsplit`) with
`L_p ⊆ G(ℚ_{p₀})` and `K^{p₀} ⊆ G(𝔸_f^{p₀})`.

## Main statements

**Contractions.** For `K`-vector spaces `V_p`, `V_a` and a linear form `φ` on `V_a`,
`rightContract φ : V_p ⊗ V_a → V_p` is `u ⊗ y ↦ φ(y) u`. It commutes with `T ⊗ 1`
(`rightContract_rTensor`), and a tensor is determined by its contractions against all linear
forms (`eq_zero_of_forall_rightContract`, `ext_rightContract`).

**Globalization.** `localCosetMap hsplit : G(ℚ_{p₀})/L_p → G(𝔸_f)/J` is `x L_p ↦ x J`; for
`k ∈ J` it intertwines translation by `k` with translation by the `p₀`-component of `k`
(`smul_localCosetMap`). For a field `R` and `a ∈ R[G(ℚ_{p₀})/L_p]^{L_p}` (`HeckeSpace R Lp Lp`),
`globalizeHecke hsplit R a ∈ LevelHeckeAlgebra R J` is the push-forward of `a` along
`localCosetMap`; it is `J`-invariant. `heckeAct_globalizeHecke` says that on `J`-fixed vectors
of a representation `ρ` of `G(𝔸_f)`, it acts as `a` acts on the same vectors viewed as
`L_p`-fixed vectors of `ρ` restricted along the local inclusion.

**Rational spherical functions.** For `f ∈ LevelHeckeAlgebra ℚ Lp` and a field `R` of
characteristic zero, `globalizeRational hsplit R f` is the globalization of `f` with
coefficients in `R`. It acts on `J`-fixed vectors as the Library's `splitLocalHeckeAction ρ hsplit f`
(`globalizeRational_smul`), and extension of coefficients from `R` to `M` sends it to
`globalizeRational hsplit M f` (`changeCoefficientRing_globalizeRational`).

**Factorized representations.** Let `π_f` be a representation of `G(𝔸_f)` over a field `K` of
characteristic zero on `V`, with an equivalence `e : π_f ≅ π_{p₀} ⊠ π^{p₀}` onto the tensor
product of a representation `π_{p₀}` of `G(ℚ_{p₀})` on `V_p` and a representation `π^{p₀}` of
`G(𝔸_f^{p₀})` on `V_a`, each composed with the corresponding projection. `equiv_apply`,
`equiv_localInclusion` and `equiv_awayInclusion` express `e ∘ π_f(g)` in these coordinates. For
`v ∈ π_f^J` and every `φ`, `rightContract φ (e v)` is `L_p`-fixed
(`rightContract_mem_fixedVectors`), and contraction intertwines `splitLocalHeckeAction f` with
the local action `KottwitzLocal.sphericalHeckeAction π_{p₀} f` on `π_{p₀}^{L_p}`
(`rightContract_splitLocalHeckeAction`).

**`exists_smul_eq_of_mem_fixedVectors` (the spherical line).** Let `k` be an algebraically closed
field of characteristic zero with `K → k`, assume the Hecke algebra `LevelHeckeAlgebra k Lp` is
commutative, `π_f` is admissible and `k ⊗_K π_f` is irreducible. If `u₀ ∈ π_{p₀}^{L_p}` is nonzero
and some `y ∈ V_a` has `φ(y) = 1`, then every `w ∈ π_{p₀}^{L_p}` is a multiple `c u₀`, `c ∈ K`.

**`splitLocalHeckeAction_eq_smul`.** Under the same hypotheses on `k`, the Hecke algebra of
`L_p`, `π_f` and `e`, and assuming `π_f^J ≠ 0`, every rational spherical function
`f ∈ LevelHeckeAlgebra ℚ Lp` acts on `π_f^J` by the scalar
`KottwitzLocal.sphericalHeckeTrace π_{p₀} f = tr(f | π_{p₀}^{L_p})`.

## Origin

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5, printed p. 663: since `f_p` is bi-invariant under `K_p`,
`tr π_f(f^p f_p)` vanishes unless `π_p` is unramified, and then equals
`tr π^p(f^p) · tr π_p(f_p)`. The statement here is the fixed-vector form of this factorization
of traces at a level `L_p × K^{p₀}`: the global Hecke element attached to `f_p` acts on
`π_f^J ≅ π_{p₀}^{L_p} ⊗ (π^{p₀})^{K^{p₀}}` through the first factor, and `π_{p₀}^{L_p}` is a line
when the Hecke algebra of `L_p` is commutative. The bound `dim π_{p₀}^{L_p} ≤ 1` for commutative
Hecke algebras is the corollary on printed p. 179 of D. Flath, *Decomposition of
representations into tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979), used through
the Library's `HeckeFactorization.firstFixed_le_descent`.

## The Lean proof

**Contractions.** `rightContract φ` is `φ` on the right factor followed by `V_p ⊗ K ≅ V_p`. For
the extensionality statement, a basis `b` of `V_a` gives the coordinates of a tensor in
`V_p ⊗ V_a ≅ (b →₀ V_p)` (`TensorProduct.equivFinsuppOfBasisRight`), and the `i`-th coordinate is
the contraction against the coordinate form `b.coord i`.

**Globalization.** `globalizeHecke` is `Finsupp.mapDomain localCosetMap a`; `J`-invariance
follows from `smul_localCosetMap` and the `L_p`-invariance of `a` at the `p₀`-component of
`k ∈ J`. `smul_localCosetMap` writes `k = ι_{p₀}(k_{p₀}) · ι^{p₀}(k^{p₀})`, uses that the two
inclusions commute, and absorbs `ι^{p₀}(k^{p₀}) ∈ J` on the right. `heckeAct_globalizeHecke`
unfolds the Hecke action as a finite linear combination of translates (`frobenius`) and uses
`Finsupp.linearCombination_mapDomain`. `globalizeRational_smul` then matches
`splitLocalHeckeAction_coe`, and `changeCoefficientRing_globalizeRational` compares the
coefficients `f(q) ∈ ℚ` mapped to `R` and then to `M` (`map_ratCast`).

**The spherical line.** Transport `π_f` to `G(ℚ_{p₀}) × G(𝔸_f^{p₀})` along `localSplit`;
admissibility is preserved (`isAdmissible_comp_continuousMulEquiv`) and so is irreducibility
over `k`. Let `S = e⁻¹(u₀ ⊗ V_a) ⊆ V`. Every vector of `S` is fixed by `L_p × 1` (it is
`e⁻¹(u₀ ⊗ y')` and `u₀` is `L_p`-fixed), `S` is stable under `1 × G(𝔸_f^{p₀})`
(`equiv_awayInclusion`), and `S ≠ 0` because `e⁻¹(u₀ ⊗ y)` has contraction `u₀ ≠ 0`. The
Library's `HeckeFactorization.firstFixed_le_descent` (which uses the commutativity of the
Hecke algebra over `k` and the irreducibility over `k`) then says that all vectors fixed by
`L_p × 1` lie in `S`. For `w ∈ π_{p₀}^{L_p}`, the vector `e⁻¹(w ⊗ y)` is fixed by `L_p × 1`,
so `w ⊗ y = u₀ ⊗ y'` for some `y'`; contracting with `φ` gives `w = φ(y') u₀`.

**The scalar.** Pick `v₀ ∈ π_f^J` nonzero. Some contraction `u₀ = rightContract φ (e v₀)` is
nonzero; it is `L_p`-fixed, and `φ` is surjective, so `φ(y) = 1` for some `y`. By the spherical
line, `π_{p₀}^{L_p} = K u₀` has dimension `1`, so the local action of `f` is a scalar `c₀`, which
is its trace. For `v ∈ π_f^J`, every contraction of `e(f · v)` is the local action of `f` on the
corresponding contraction of `e(v)` (`rightContract_splitLocalHeckeAction`), that is, `c₀` times
it; by `ext_rightContract`, `f · v = c₀ v`.
