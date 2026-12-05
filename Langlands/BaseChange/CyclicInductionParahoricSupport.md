# The lemma of Waldspurger VI 3

`Langlands.BaseChange.CyclicInductionParahoricSupport` proves
`cyclicInductionParahoricSupport : CyclicInductionParahoricSupportStatement`, together with the
lemmas it collects.

## Setting

`F` is a `p`-adic field (`PadicField p`) with integer ring `O`, maximal ideal `𝔭` and uniformizer
`π`, `n = r + 1` and `V = F^n`. `E` is a finite extension field of `F` with integer ring `S`,
ramification index `e = subfieldRamificationIndex F E` and residue degree
`f = subfieldResidueDegree F E`, acting `F`-linearly on `V` (`Module E V` with
`IsScalarTower F E V`); `M x` is multiplication by `x ∈ E^×` on `V`.

From the modules `CompositionParahoric` and `RepeatedBlockShape`: for a block shape `B` of `n`,
`compositionChain hπ B` is the composition lattice chain of `B` in `V` and `J0 F (blkOf B)` is the
parahoric subgroup of `GL_n(F)` attached to `B`; `iwahoriRotation hπ r` is the matrix `ζ` with
ones on the superdiagonal and `π` in the lower left corner; for a block shape `α` of `s` with
`e s = n`, `repeatShape α e n hN`, written `α^e`, repeats the blocks of `α` `e` times.
`CriticalDerived.Shifts L d x` (Library) says that the automorphism `x` maps each lattice `L_i`
of the chain `L` onto `L_{i+d}`, and `L.mapUnit P` is the image chain `(P L_i)_i`.

## Statement

`CyclicInductionParahoricSupportStatement` (universes of `F` and `E`) says: let `ϖ_E` be a
uniformizer of `S` and `δ ∈ E^×`, `ν ∈ ℤ`, `b, a ∈ S^×` with

- `δ = b ϖ_E^ν`;
- `δ^e π^{-ν} = a`, and the residue class of `a` generates the residue field of `S` over that
  of `O` (`Algebra.adjoin O {residue a} = ⊤`);
- `gcd(ν, e) = 1` and `p ∤ e`.

Let `γ' ∈ GL_n(O)` have entries below the diagonal in `𝔭` and diagonal entries `≡ 1 mod 𝔭`, and
let `M δ` commute with the automorphism `γ'₀` of `V` given by `γ'`. Let `D` be a block shape of
`n` all of whose blocks have size `f`, such that `M x` normalizes `compositionChain hπ D` for
every `x ∈ E^×`. Let `α` be a block shape of `s` with `e s = n` and `g ∈ GL_n(F)`, and let `γ` be
the matrix of `M δ · γ'₀`. If

`ζ^{-ν s} g^{-1} γ g ∈ J0 F (blkOf α^e)`,

then `f` divides every block size of `α`, and `g = g' u` (as automorphisms of `V`, `g` and `u`
acting through their matrices) with `g'` an `E`-linear automorphism of `V` and
`u ∈ J0 F (blkOf α^e)`. The theorem is `dvd_and_exists_linearEquiv_mul_mem_J0_of_conj_mem`.

The module also proves:

- `shifts_mapUnit_conj`: if `x` shifts a lattice chain `L` by `d`, then `P x P^{-1}` shifts
  `L.mapUnit P` by `d`;
- `shifts_rotationUnit_pow`: if `s ≤ n` and `IsShiftPeriodic B s t`, then `ζ^s` shifts
  `compositionChain hπ B` by `t` (the bound is needed: for `n = 2`, `s = 4` both tests in
  `IsShiftPeriodic B 4 0` are vacuous, while `ζ^4 = π²` sends `𝒪_F²` onto the proper sublattice `π² 𝒪_F²`);
- `shifts_toLin_of_mem_J0`: elements of `J0 F (blkOf B)` shift `compositionChain hπ B` by `0`.

## Proof

The three lemmas. For `shifts_mapUnit_conj`, `v ∈ P L_i` means `P^{-1} v ∈ L_i`
(`mem_mapUnit_lattice`), and `P^{-1} (P y P^{-1}) v = y (P^{-1} v)`; this is applied to `x` with
shift `d` and to `x^{-1}` with shift `-d`, and `P x^{-1} P^{-1} = (P x P^{-1})^{-1}`. For
`shifts_rotationUnit_pow`, `rotationUnit_pow_mem_compositionChain_iff` of `CompositionParahoric`
says `ζ^s v ∈ L_{i+t} ↔ v ∈ L_i`; applied at `i − t` to `ζ^{-s} v` it gives the condition on
`ζ^{-s}`. For `shifts_toLin_of_mem_J0`, an element of `J0 F (blkOf B)` acts as a unit of the
order of the chain (`toLin_mem_unitFiltration_zero_compositionChain_iff` and the Library's
`mem_unitFiltration_zero`), so it and its inverse map each lattice into itself.

The lemma. Let `C = α^e` and `t` the number of blocks of `α`; `compositionChain hπ C` has
`e t` blocks, hence period `e t`. Since `IsShiftPeriodic C s t` (`isShiftPeriodic_repeatShape`),
`ζ^s` shifts this chain by `t`, so `ζ^{ν s} = (ζ^s)^ν` shifts it by `ν t` (`Shifts.zpow`). Put
`x = g^{-1} γ g` and `u = ζ^{-ν s} x ∈ J0 F (blkOf C)`; then `u` shifts the chain by `0`, and
`x = ζ^{ν s} u` shifts it by `ν t` (`Shifts.mul`). By `shifts_mapUnit_conj`, `g x g^{-1}`, which
is `M δ · γ'₀`, shifts the image chain `g L^C` by `ν t`. Its period is `e t`
(`period_mapUnit`), so `(ν t) e = (e t) ν`. Let `c` be the unit with `π = c ϖ_E^e`
(`baseUniformizer_factorization`). Then `subfield_normalizes_of_cuspidal_mul_positiveIwahori` of
`CyclicInductionCuspidalSupport`, applied to `g L^C` with shift `ν t`, shows that every `M x`,
`x ∈ E^×`, normalizes `g L^C`. Finally `dvd_and_exists_linearEquiv_mul_mem_J0` of
`SubfieldParahoricFactorization` (from the normalization of `compositionChain hπ D` and of
`g L^C`) gives `f ∣ α_i` for all `i` and `g = g' u` with `u ∈ J0 F (blkOf C)`.

## Relation to the source

Waldspurger (VI 1) fixes a finite extension `F'/F` of ramification index `e`, residue degree `f`,
`n' = n / ef`, `G' = GL(n', F')`, and an `F`-linear isomorphism `ψ : F'^{n'} → F^n` compatible
with the lattice chains (`ψ(L_{i,G'}) = L_{if,G}`), giving the embedding `i_ψ : G' → G`. In VI 2
he calls `δ ∈ F'^×` `F'/F`-cuspidal if `gcd(v_{F'}(δ), e) = 1` and the reduction of
`δ^e ϖ_F^{-v_{F'}(δ)}` generates the residue field of `𝒪_{F'}` over that of `𝒪_F`. In VI 3 he
writes `I^1_{G'}` for the first congruence subgroup of the Iwahori subgroup of `G'` (diagonal
coefficients `≡ 1`), identifies `F'^×` with the centre of `G'`, and states: for `δ ∈ F'^×`
`F'/F`-cuspidal, `γ' ∈ I^1_{G'}`, `α ∈ P(n/e)` and `g ∈ G` with `gcd(e, p) = 1`, put
`γ = δ γ'` and `d = v_{F'}(δ)`; if `g^{-1} i_ψ(γ) g ∈ ζ^{dn/e} I_{α^e}`, then `α = f α'` for some
`α' ∈ P(n')` and `g ∈ i_ψ(G') I_{α^e}`.

The statement here is this lemma with `F' = E` acting on `F^n` (through `ψ`, so that `i_ψ(G')`
is the group of `E`-linear automorphisms of `F^n` and `i_ψ(δ)` is `M δ`), `d = ν`, `n / e = s`,
and `I_{α^e} = J0 F (blkOf α^e)`. Two hypotheses are stated in the form used by the proof: the
compatibility of `ψ` is the hypothesis that `E^×` normalizes the composition chain of
`(f, …, f)`, whose lattices are the `L_{if,G}` (see the page of `SubfieldParahoricFactorization`),
and `i_ψ(γ')` for `γ' ∈ I^1_{G'}` is replaced by a matrix `γ'` of `GL_n(O)` in the positive
Iwahori subgroup of `G` commuting with `M δ`. Of `γ' ∈ I^1_{G'}` the source's proof uses that
`γ'` commutes with `δ` and that `γ'^{p^s} → 1` (step (2)); the hypothesis here gives this limit
(`CyclicInductionIwahoriContraction`, used inside `CyclicInductionCuspidalSupport`). The module
does not prove that `i_ψ(I^1_{G'})` lies in the positive Iwahori subgroup of `G`. The
cuspidality data are given by the factorization
`δ = b ϖ_E^ν` and the unit `a = δ^e π^{-ν}`. The source's conclusion `α = f α'` is the
divisibility `f ∣ α_i` for every block. The proof follows the source: steps (1)–(4) are
`CyclicInductionCuspidalSupport` (with the shift of `g L^{α^e}` by `γ` read off from
`ζ^{dn/e} I_{α^e}` as above), and step (5) and the conclusion are
`SubfieldParahoricFactorization`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the compatible isomorphism `ψ` and `i_ψ`,
printed p. 883), VI 2 (`F'/F`-cuspidal elements, printed p. 883) and VI 3 (the lemma and its
proof, printed pp. 883–885).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
