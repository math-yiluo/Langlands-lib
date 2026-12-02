# The Swan conductor of the restriction of an induced representation (Mackey)

Module `Langlands.Correspondence.Laumon.InducedRestrictionSwan`, namespace
`Langlands.Henniart.Laumon`.

## Definitions

Let `G`, `D`, `H` be groups, `ιD : D →* G` a homomorphism and `ιH : H →* G` an injective
homomorphism.

* `restrictInduceSubgroup ιD ιH s : Subgroup D` for `s : G`: the subgroup
  `D_s = {d ∈ D | s⁻¹ ιD(d) s ∈ ιH(H)}`, the preimage under `ιD` of `s ιH(H) s⁻¹`
  (`mem_restrictInduceSubgroup`). The instance `finiteIndex_restrictInduceSubgroup` gives it
  finite index when `ιH(H)` has finite index in `G`, as the preimage of a finite-index subgroup
  (Mathlib's instance for `Subgroup.comap`).
* `restrictInduceConj ιD ιH hιH s : D_s →* H`, `d ↦ ιH⁻¹(s⁻¹ ιD(d) s)`, built from Mathlib's
  `MonoidHom.subgroupComap` and the inverse `InductionAlong.rangeInverse` of `ιH` on its range.
  `apply_restrictInduceConj` states `ιH (restrictInduceConj … d) = s⁻¹ * ιD d * s`.

In Serre's notation (below), with `K = ιD(D)` and `H` identified with `ιH(H)`, `D_s` is the
preimage under `ιD` of Serre's `H_s = s ιH(H) s⁻¹ ∩ ιD(D)`, and `A` restricted along
`restrictInduceConj` is the pullback along `ιD` of `ρ^s(x) = ρ(s⁻¹ x s)`. When `ιD` is injective
(as for the inclusion of a decomposition group), `ιD` identifies `D_s` with `H_s`; in general
`D_s` contains the kernel of `ιD`.

## Statement

`InducedRestrictionSwanStatement` (universes `uK uΩ uG uD uH uV uT` of the local field, its
separable closure, the groups `G`, `D`, `H`, the representation carrier and the index type).
This module states it and does not prove it.

Data and hypotheses:

* `K` a nonarchimedean local field (`[IsNonarchimedeanLocalField K]`), `Ω` a separable closure
  (`[IsSepClosure K Ω]`), `ℓ` a prime with `(ℓ : 𝓀[K]) ≠ 0`;
* `G` and `D` topological groups, `H` a group with a topology;
* `f : D →* (Ω ≃ₐ[K] Ω)` a topological embedding whose range contains wild inertia
  `Langlands.Ramification.Local.localWildInertia K Ω` (the hypotheses of
  `SlopesExactStatement` for `D`);
* `ιD : D →* G` continuous, `ιH : H →* G` an open embedding with range of finite index;
* `A : FiniteRepresentation (PadicAlgCl ℓ) H`, continuous (`IsLadicContinuous`) and defined over
  a finite extension of `ℚ_ℓ` (`IsLadicDefinedOverFiniteExtension`);
* a finite type `T` and `s : T → G` such that every `g : G` is `ιD d * s t * ιH h` for exactly
  one `t` (and some `d`, `h`): `s` is a system of representatives of the double cosets
  `ιD(D) \ G / ιH(H)`.

Conclusion, in `ℝ`:

`ladicSwan f (restrict ιD (induceAlong ιH _ A)) =
  Σ_{t : T} ladicSwan f (induce (restrictInduceSubgroup ιD ιH (s t))
    (restrict (restrictInduceConj ιD ιH _ (s t)) A))`.

Here `FiniteRepresentation.induceAlong` and `FiniteRepresentation.induce` are the Library's
finite-index induction (Mathlib's coinduction on equivariant functions,
`Langlands.WeilDeligne.InductionAlong` and `Langlands.Weil.Representation.Induction`), and
`ladicSwan` is Laumon's Swan conductor `s(V)` of `Langlands.Correspondence.Laumon.Slopes`,
for `D` acting through `f`.

## Mathematical content

Serre, *Linear Representations of Finite Groups* (`serre-1977-linear-representations`), §7.3,
Proposition 22, printed p. 58 (PDF p. 66): for subgroups `H`, `K` of a finite group `G`, a
representation `W` of `H` and a set `S` of representatives of the double cosets `K s H`,
`Res_K Ind_H^G W` is isomorphic to the direct sum over `s ∈ S` of `Ind_{H_s}^K W_s`, where
`H_s = sHs⁻¹ ∩ K` and `W_s` is `W` with `x ∈ H_s` acting by `ρ(s⁻¹ x s)`. The argument does not
use finiteness of `G`, only that the double cosets are finitely many, which holds when `H` has
finite index. For the coinduced model of `induce` (functions `φ` on `G` with
`φ(h g) = h · φ(g)`, `G` acting by right translation), the summand of `s` is the space of
functions supported on `ιH(H) s⁻¹ ιD(D)`, identified with `Ind_{D_s}^D` by `φ ↦ (d ↦ φ(s⁻¹ ιD(d)))`.

The Library's `Langlands.ProfiniteCohomology.mackeyIso` (module
`Langlands.Cohomology.Profinite.Mackey.Decomposition`) is this decomposition for Mathlib's
`Rep.coind`, as an isomorphism of biproducts in `Rep k H`, with the coefficient ring and the
groups in one universe; it indexes the summands by the double cosets `U \ G / ι(H)` with
`H_x = ι⁻¹(x⁻¹ U x)`, which is the present `restrictInduceSubgroup ιD ιH s` for `x = s⁻¹`.

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil* (`laumon-1987-fourier-weil`), (2.1.2.5), p. 152: `s(V) = Σ_λ λ dim V_λ`. The slope
decomposition is exact in short exact sequences of continuous representations with a finite
model (`SlopesExactStatement`, module `Langlands.Correspondence.Laumon.Slopes`), so `s` is
additive in finite direct sums. The summands are continuous with finite models: `D_s` is open
in `D` (the preimage of the open subgroup `s ιH(H) s⁻¹`), `restrictInduceConj` is continuous, and a
representation induced from an open subgroup of finite index is continuous with the matrix
entries of the original one.
