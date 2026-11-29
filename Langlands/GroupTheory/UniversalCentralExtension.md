# Universal central extensions of groups

## Definitions

In `Langlands.GroupTheory`, `IsCentralExtension p` says that the group
homomorphism `p : E →* G` is surjective and that its kernel is contained in the
center of `E`. This is Steinberg's definition of a central extension `(π, G′)`
of `G`, stated on the projection.

`IsCentralExtension.toGroupExtension` packages the data as the Mathlib
`GroupExtension p.ker E G`. The inclusion is the subtype homomorphism of
`p.ker`, the projection is `p`, and exactness is `Subgroup.range_subtype`.
`toGroupExtension_inl` and `toGroupExtension_rightHom` record the two maps.
`toGroupExtension_range_inl_le_center` gives centrality in the form
`S.inl.range ≤ Subgroup.center E` used for Mathlib group extensions.
Conversely, `IsCentralExtension.of_groupExtension` shows that the projection of
a `GroupExtension` with central kernel is a central extension projection.

`IsUniversalCentralExtension.{v} p` says that `p` is a central extension
projection and that for every group `H : Type v` and every central extension
projection `q : H →* G` there is exactly one homomorphism `f : E →* H` with
`q.comp f = p`. Steinberg quantifies over all central extensions of `G`. The
Lean predicate quantifies over the middle groups in one universe `v`, the first
universe parameter of the definition. `v` is independent of the universes of
`E` and `G`.

## Comparison homomorphism

`IsUniversalCentralExtension.lift` chooses the homomorphism `f` for a
competing central extension `q`. `comp_lift` and `lift_apply` state
`q ∘ lift = p`. `lift_unique` says that every `f` with `q.comp f = p` equals
`lift`, and `hom_ext` says that any two such homomorphisms are equal. When
`v` is the universe of `E`, `lift_self` identifies the comparison homomorphism
from `p` to itself, taken as a competing extension, with the identity of `E`.

## Perfect middle groups

Changing either argument of a commutator in a central extension multiplies it by
a central kernel element. `IsCentralExtension.commutatorElement_eq_of_map_eq`
uses the two commutator product identities to remove these factors, so a
commutator `⁅a, b⁆` depends only on `q a` and `q b`. If two homomorphisms
from `E` have the same composite with `q`, they therefore agree on the
commutators of `E`. `IsCentralExtension.hom_eq_of_comp_eq` extends this
agreement to the commutator subgroup, which is all of `E` under
`Group.IsPerfect E`. `IsUniversalCentralExtension.of_exists_lift` combines this
uniqueness with the existence of comparison homomorphisms. It shows that a
central extension projection `p : E →* G` with `E` perfect is universal for
`Type v` if for every central extension projection `q : H →* G` with
`H : Type v` there is a homomorphism `f : E →* H` with `q.comp f = p`.

## Lifting automorphisms of the base

For `h : IsUniversalCentralExtension.{u} p` with `E : Type u`,
`IsUniversalCentralExtension.liftAut h : MulAut G →* MulAut E` lifts the
automorphisms of the base. Let `σ : MulAut G`. Then `σ⁻¹ ∘ p` is a central
extension projection with middle group `E`, by `IsCentralExtension.postcomp`.
The lift of `σ` is the universal comparison homomorphism `E →* E` to this
projection, so `p ∘ (lift of σ) = σ ∘ p`. Composing the lifts of `σ` and `σ⁻¹`
in either order gives an endomorphism over `p`. By uniqueness this endomorphism
is the identity, so the lift of `σ` is an automorphism. The same uniqueness
gives compatibility with the identity and with multiplication.

The commuting square characterizes the lifts:

- `project_liftAut`: `p (liftAut h σ e) = σ (p e)` for every `e : E`;
  `comp_liftAut` states the same square as an equality of homomorphisms;
- `hom_eq_liftAut`: every endomorphism `f : E →* E` with `p (f e) = σ (p e)` for
  all `e` is the underlying homomorphism of `liftAut h σ`;
- `liftAut_unique` and `eq_liftAut_iff`: an automorphism `τ` of `E` equals
  `liftAut h σ` if and only if `p (τ e) = σ (p e)` for all `e`.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, notes prepared by John
Faulkner and Robert Wilson, University Lecture Series 66, AMS, 2016, Chapter 7.
The registered source `steinberg-2016-lectures-chevalley-groups` has SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`. On these
pages the PDF page number is the printed page number plus 13.

- Printed p. 47 (PDF p. 60): the definitions of a central extension and of a
  universal central extension.
- Printed p. 48 (PDF p. 61): property (iv′), the criterion for perfect groups.
  For uniqueness, part (b) of the proof of (iv) uses that
  `x ↦ φ(x) φ′(x)⁻¹` is a homomorphism into an abelian group. The Lean proof uses
  the commutator observation below instead.
- Printed p. 49 (PDF p. 62): property (ix), the unique completion of the square
  over a homomorphism `ρ : G → G′` of base groups. `liftAut` is the case
  `G′ = G`, `ρ = σ` and `(π′, E′) = (p, E)`. Steinberg completes the square
  through the fibre product `{(x, e′) : ρ x = π′ e′}`. Here the universal
  property is applied directly to `σ⁻¹ ∘ p`, which keeps the competing middle
  group equal to `E`.
- Printed p. 50 (PDF p. 63): observation (2) in the proof of Theorem 10, that a
  commutator in a central extension depends only on the classes of its
  arguments modulo the kernel.
