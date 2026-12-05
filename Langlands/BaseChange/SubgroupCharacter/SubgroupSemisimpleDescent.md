# Semisimple descent for an open subgroup of the units

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent` carries out the
descent of a conjugation-invariant distribution near a semisimple element for an open subgroup
`K` of the unit group of a finite-dimensional algebra. The conjugating group is `K` itself, not
the whole unit group. The intended case is `R = M_n(F)` and `K = det⁻¹(N)` for an open subgroup
`N` of finite index in `Fˣ`. A distribution invariant under conjugation by `K` then descends to
a distribution on the centralizer of `s` that is invariant only under the centralizer units
lying in `K`.

## Setting

Throughout, `F` is a nontrivially normed field that is a proper metric space (`ProperSpace F`),
`R` is a finite-dimensional normed `F`-algebra, `α : R ≃ₐ[F] R` an algebra automorphism,
`S = adjointFixedAlgebra α` its fixed algebra and `U = adjointConjugationDomain α` the Library's
open descent domain in `S` (the points `y` with `1 + y` a unit of `S` such that the differential
of `(g, y) ↦ g (1 + y) α(g)⁻¹` at `(1, y)` is surjective). Some of the auxiliary results, and
the declarations listed below where this is said, also assume `R` complete. `K` is a subgroup of
`Rˣ` and `s ∈ K`. All statements that use `s` assume that `α` is conjugation by `s` on units:
`Units.map α g = s g s⁻¹` for every `g : Rˣ`. Then `S` is the centralizer of `s`.

The three propositions of the module and the theorems proving them have different parameters;
each is listed in full with its statement below. In outline, the propositions themselves carry
only Borel σ-algebras and measures, together with completeness of `R` (for the last two) and
ultrametricity of the norm of `F` (for the last one). The analytic hypotheses on `R` (ultrametric norm, second countability,
local compactness, total disconnectedness, completeness) and on `K` and `S`, the invariance and
Haar conditions on the measures, and the hypothesis that `Units.val : Rˣ → R` is an open
embedding are hypotheses of the theorems that prove the propositions. The intended case, `F` a
nonarchimedean local field and `R = M_n(F)`, satisfies all of them.

## Definitions

- `adjointSliceUnit α y`: the unit `1 + y` of `R` for `y ∈ U` (`adjointSliceUnit_val`). It is
  continuous and fixed by `α`.
- `subgroupConjugationDomain α K`, written `U_K`: the points `y ∈ U` with `1 + y ∈ K`. It is
  open when `K` is open (`isOpen_subgroupConjugationDomain`), and its inclusion into `U` is an
  open embedding.
- `subgroupSliceUnit α K y`: the unit `1 + y` as an element of `K`, for `y ∈ U_K`.
- `subgroupSliceConjugation α K s`: the map `K × U_K → K`, `(g, y) ↦ g (s (1 + y)) g⁻¹`.
  Under the hypothesis on `α` it equals the Library's map `adjointConjugationOnUnits α`
  followed by right translation by `s` (`subgroupSliceConjugation_val`).
- `subgroupFixedUnits α K`: the units of `S` whose image in `Rˣ` lies in `K`, a subgroup of
  `Sˣ`. `subgroupFixedUnitsInclusion α K u` is the image of such a unit in `K`.
- `subgroupSliceHomeomorph α K u`: conjugation by `u ∈ subgroupFixedUnits α K` restricted to
  `U_K`. It preserves `U_K` because the unit `1 + uyu⁻¹` is `u (1 + y) u⁻¹`
  (`adjointSliceUnit_conjugation`, `mem_subgroupConjugationDomain_conj_iff`). It preserves the
  restriction to `U_K` of every measure on `S` preserved by conjugation by `u`
  (`subgroupSliceHomeomorph_measurePreserving`).

`isTestPushforward_comp_homeomorph` composes a test pushforward with a measure-preserving
homeomorphism of the target. `isClopen_inter_subgroupConjugationDomain` shows that a clopen set
`C ⊆ U` meets `U_K` in a clopen set, and `zero_mem_subgroupConjugationDomain` that `0 ∈ U_K`
when `0 ∈ U`.

## Statements and proofs

The three propositions below are stated as Prop-valued definitions and proved in the module.

**Test pushforward.** `SubgroupDescentPushforwardStatement α K s ν μ` has as parameters `F`,
`R` and `α` as in the setting (`F` proper, `R` finite-dimensional; completeness of `R` is not a
parameter), Borel σ-algebras on `R`, `Rˣ` and `S`, the subgroup `K` with `s ∈ K`, an additive
Haar measure `ν` on `S` and a Haar measure `μ` on `Rˣ`. It asserts: if `K` is open and `α` is
conjugation by `s`, then `subgroupSliceConjugation α K s` has a test pushforward `P` from the
product of the restrictions of `μ` to `K` and of `ν` to `U_K` onto the restriction of `μ` to `K`
(`SchwartzBruhat.IsTestPushforward`: integrating `P f` against `g` on `K` equals integrating
`f · (g ∘ subgroupSliceConjugation)` on `K × U_K`).

`exists_subgroupDescentPushforward` proves it under the further hypotheses that `R` is
complete, its norm is ultrametric (`IsUltrametricDist R`), `R` is second countable, locally
compact and totally disconnected, `μ` is also right invariant, and `Units.val : Rˣ → R` is an
open embedding. The proof starts from the Library's `semisimpleDescentPushforward` on `Rˣ × U`,
composes with right translation by `s` (which preserves `μ`), restricts the source to the open
set `K × U_K` with `embeddedTestPushforward`, and restricts the target to `K` with
`SchwartzBruhat.IsTestPushforward.exists_openTarget`. The restricted product measure is
identified with the product of the restrictions by a comparison of pulled-back product measures.

**Descended distribution.** `SubgroupSemisimpleDescentDistributionStatement α K s μK ν D` has
as parameters `F`, `R` and `α` as in the setting with `R` complete, Borel σ-algebras on `Rˣ`
and `S`, the subgroup `K` with `s ∈ K`, a measure `μK` on `K` that is finite on compact sets
(`IsFiniteMeasureOnCompacts μK`), a measure `ν` on `S` and a distribution `D` on `K`. It
asserts: if `K` is open, `α` is conjugation by `s`, `P` is a test pushforward of
`subgroupSliceConjugation α K s` for `μK` tensored with the restriction of `ν` to `U_K`, `D` is
invariant under conjugation by `K`, and `ν` is preserved by conjugation by every unit of `S`,
then `D.comp P` is the tensor of integration against `μK` with a distribution `T` on `U_K`, and
`T` is invariant under `subgroupSliceHomeomorph α K u` for every `u ∈ subgroupFixedUnits α K`.

`subgroupSemisimpleDescentDistribution` proves it under the further hypotheses that `K` is
Hausdorff, locally compact, totally disconnected and second countable, `S` is second countable,
`μK` is a Haar measure on `K` that is also right invariant (so bi-invariant), and the
restriction of `ν` to `U_K` is s-finite. No ultrametric hypothesis is used. The proof follows
the Library's `semisimpleDescentDistribution`. Left multiplication by `a ∈ K` in the first
factor turns the image point `x` into `a x a⁻¹` (`subgroupSliceConjugation_left`), so
`D.comp P` is left invariant in the first factor and `Distribution.haarTensorFactorization`
gives `T`. For `u ∈ subgroupFixedUnits α K` with image `w ∈ K`, the map
`(g, y) ↦ (g w⁻¹, u y u⁻¹)` leaves the image point unchanged
(`subgroupSliceConjugation_right`, which uses that `w` commutes with `s`). It preserves the
product measure, and `Distribution.pushforward_eq_of_haarTensor_symmetry` passes this symmetry
to `T`.

**Descent with cutoff.** `SubgroupSemisimpleDescentStatement α K s μ ν D` has as parameters
`F`, `R` and `α` as in the setting with the norm of `F` ultrametric (`IsUltrametricDist F`) and
`R` complete, Borel σ-algebras on `Rˣ` and `S`, the subgroup `K` with `s ∈ K`, a measure `μ` on
`Rˣ` finite on compact sets, a measure `ν` on `S` and a distribution `D` on `K`. It asserts: if
`K` is open, `α` is conjugation by `s` and is semisimple as an `F`-linear map, `D` is invariant
under conjugation by `K`, and `ν` is preserved by conjugation by every unit of `S`, then there
are

- a test pushforward `P` of `subgroupSliceConjugation α K s` for the restrictions of `μ` to `K`
  and of `ν` to `U_K`,
- a distribution `T` on `U_K` with `D.comp P` equal to integration against the restriction of
  `μ` to `K` tensored with `T`,
- a subset `C` of `S`, clopen in `S`, contained in `U_K` and containing `0`, and
- a distribution `T₀` on `S`, invariant under conjugation by `subgroupFixedUnits α K` (its
  pushforward by `UnitConjugation.conjugationHomeomorph u` is `T₀` for every `u` in that
  subgroup), supported in `C`, with
  `T₀ (extendZero f) = T f` for every test `f` on `U_K` supported in `C`.

`subgroupSemisimpleDescent` proves it under the further hypotheses that the norm of `R` is
ultrametric, `R` is second countable, locally compact and totally disconnected with its Borel
σ-algebra, `μ` is a right-invariant Haar measure, `ν` is an additive Haar measure and
`Units.val : Rˣ → R` is an open embedding. It combines the two results above, applied to the
restriction of `μ` to `K`, which is a bi-invariant Haar measure on `K`. The Library's
`semisimpleClopenDomain` supplies a clopen neighbourhood `C'` of `0` inside `U`, stable under
conjugation by the units of `S`, and `C = C' ∩ U_K`. Then `T₀` is the clopen cutoff
`Distribution.clopenCutoff` of `T` to `C`. Its invariance under `subgroupFixedUnits α K` comes
from that of `T` and the stability of `C`.

## Origin

This is the descent near a semisimple element in Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, with notes by S. DeBacker and P. J. Sally, Jr.,
University Lecture Series 16, AMS, 1999, §18, printed pp. 76–77. There the map
`(x, m) ↦ x γ m x⁻¹` from `G × U_M` to `G`, with `M` the centralizer of the semisimple element
`γ`, is submersive, and an invariant distribution `Θ` near `γ` determines a unique
`M`-invariant distribution `θ` on `U_M` with `Θ(f_α) = θ(β_α)`. Clozel, *Characters of
non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987), §3.4, pp. 154–155
(https://doi.org/10.4153/CJM-1987-008-3), gives the same construction. The module replaces `G`
by an open subgroup `K` both as the conjugating group and as the group on which `Θ` lives. The
descended distribution is then invariant under `M ∩ K`, the group `subgroupFixedUnits α K`,
which is the content of the module beyond the Library's `SemisimpleDescentDistributionStatement`.
The slice uses the additive coordinate `y` with `m = 1 + y`.
