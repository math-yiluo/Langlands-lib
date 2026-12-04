# Kernel homomorphisms of the full pinned Steinberg group from its almost-simple factors

The module `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel` builds
homomorphisms from the kernel of the full pinned Steinberg projection to Milnor `K₂`, one for
each almost-simple factor. It computes their values on the torus defects. The declarations are
in the namespace `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel`.

## Notation

`p` is a split pinning of a group scheme `G` over a field `k`, and `M` is a Chevalley model of
the pinned root datum. In the full Steinberg group, with relations (A), (B) and (B′) together,
write `x_a(z)` for the root generator, `w_a(t) = x_a(t) x_{-a}(-t⁻¹) x_a(t)` for the Weyl word,
`h_a(t) = w_a(t) w_a(-1)` for the torus word and `d_a(s, t) = h_a(s) h_a(t) h_a(st)⁻¹` for the
torus defect. `πF = pinnedFullSteinbergProjection p M` is the projection from the full
Steinberg group to the rational points of `G`; it is surjective when it is a universal central
extension, as assumed below. `fullDefect p M a s t` is `d_a(s, t)` as an element of its kernel. The
commutator is Mathlib's `⁅g, h⁆ = g h g⁻¹ h⁻¹`.

## Torus conjugation

- `projection_torusWord`: `πF (h_a(t))` is the point `a^∨(t)` of the torus.
- `coroot_character`: the root character `β` takes the value `t ^ ⟨β, a^∨⟩` at `a^∨(t)`.

Assume that `πF` is a universal central extension (hypothesis `h`).

- `conj_torusWord`: conjugation by `h_a(t)` is the action of the torus point `a^∨(t)` on the full
  Steinberg group (`pinnedFullSteinbergTorusAction`). Both automorphisms lift conjugation by
  `a^∨(t)` on the rational points, and such lifts are unique
  (`IsUniversalCentralExtension.liftAut_unique`).
- `conj_torusWord_rootGenerator`: `h_a(t) x_β(z) h_a(t)⁻¹ = x_β(t^⟨β, a^∨⟩ z)`.
- `rootGenerator_eq_commutator`: for a unit `v` with `v² ≠ 1`,
  `x_a(z) = ⁅h_a(v), x_a((v² - 1)⁻¹ z)⁆`. Indeed `⁅h_a(v), x_a(y)⁆ = x_a((v² - 1) y)`, by the
  previous formula with `⟨a, a^∨⟩ = 2` and relation (A).

## Transfer along a homomorphism

Let `f : G ⟶ H` be a homomorphism to a group scheme with a split pinning `q`. Let `M₁` be a
Chevalley model of `q`, `r` a Steinberg rank, and `π₁ = pinnedSteinbergProjection q M₁ r`. Assume
that `π₁` is a universal central extension (hypothesis `h₁`). Let `φ₁` be a homomorphism from the
kernel of `π₁` to Milnor `K₂`. `CentralExtensionKernelTransfer.lift` gives a homomorphism
`lift` from the full Steinberg group to the central pushout of `π₁` along `φ₁`, lying over
`f ∘ πF`. `CentralExtensionKernelTransfer.kernelHom` gives the homomorphism from the kernel of
`πF` to Milnor `K₂`. Write `j` for the map of the Steinberg group of `q` into the pushout, and
`x'_b`, `h'_b`, `d'_b` for the generators, torus words and torus defects there.

Fix roots `a` of `p` and `b` of `q` with:

- `hco`, `hco'`: `f` carries the coroot maps of `a` and `-a` to those of `b` and `-b`;
- `hc`, `hc'`: `f` carries the signed root point of `a` at `t` to that of `b` at `c t`, and the
  signed root point of `-a` at `t` to that of `-b` at `c⁻¹ t`, for a unit `c`;
- `v`, `hv`: a unit `v` with `v² ≠ 1`, used to write root generators as commutators.

The results are:

- `projection_torusWord_of_corootHom`: `π₁ (h'_b(v))` is the image under `f` of `πF (h_a(v))`.
- `lift_rootGenerator`: `lift (x_a(z)) = j (x'_b(c z))`. Write both generators as commutators
  with torus words by `rootGenerator_eq_commutator` here and
  `PinnedSteinbergDefect.rootGenerator_eq_commutator` for `q`. The entries have matching images,
  by `projection_torusWord_of_corootHom` and `hc`, so the lifts of the commutators agree
  (`CentralExtensionKernelTransfer.lift_commutator`).
- `lift_weylWord`: `lift (w_a(t)) = j (w'_b(c t))`, from the three factors, with `hc'` for the
  middle one.
- `lift_torusWord`: `lift (h_a(t)) = j (h'_b(c t) h'_b(c)⁻¹)`, since `w'_b(ct) w'_b(-c)` is
  `h'_b(ct) h'_b(c)⁻¹` (`SteinbergPresentationData.weylWord_mul_weylWord_neg_eq_torusWord`).
- `lift_torusDefect`: `lift (d_a(s, t))` is the image of
  `d'_b(s, c)⁻¹ d'_b(t, c)⁻¹ d'_b(s, t) d'_b(st, c)`. Write `h'_b(xc) h'_b(c)⁻¹` as
  `d'_b(x, c)⁻¹ h'_b(x)` and use that the torus defects of `q` are central.
- `kernelHom_fullDefect`: if `φ₁ (d'_b(x, y)) = {x, y}^n` for all units `x, y`, then
  `kernelHom (d_a(s, t)) = {s, t}^n`. By `kernelHom_eq_of_lift_eq` the value is
  `{s, c}^{-n} {t, c}^{-n} {s, t}^n {st, c}^n`. Since `{st, c} = {s, c}{t, c}`, this is
  `{s, t}^n`.
- `lift_rootGenerator_eq_one`: if `f` kills the root points of `a`, then `lift (x_a(z)) = 1`. In
  the commutator form, the lift of the second entry lies over `1`, so it is in the central image
  of Milnor `K₂`, and the commutator is trivial.
- `kernelHom_fullDefect_eq_one`: if `f` kills the root points of `a` and `-a`, then
  `kernelHom (d_a(s, t)) = 1`.

## Almost-simple factors

Let `D : SimplyConnectedAlmostSimpleProduct G` be a decomposition of a semisimple `G` into simply
connected almost-simple factors. Let `F` be a compatible maximal torus of the factor `i`, with
root datum `R`, and `F.inducedPinning D hG p hR` the induced pinning of the factor. Take
`f = D.projection i`.

- `corootHom_comp_projection`: the ambient coroot map of a factor root `b`, followed by the
  projection, is the coroot map of `b` for the induced pinning
  (`FactorMaximalTorus.coroot_projection`).
- `kernelHom_fullDefect_factor`: for a root `b` of the factor and the ambient root
  `F.rootIndex … b`, if `φ₁ (d'_b(x, y)) = {x, y}^n`, then
  `kernelHom (d_{F.rootIndex … b}(s, t)) = {s, t}^n`. The scalars come from
  `FactorSteinbergRoot.exists_projection_pinnedSteinbergRoot` for `b` and for `-b`
  (`FactorSteinbergRoot.rootIndex_negIndex`). They are reciprocal by
  `FactorSteinbergRoot.mul_eq_one_of_projection_pinnedSteinbergRoot`.
- `kernelHom_fullDefect_other_factor`: for a root `a` of another factor, and any pinning of the
  factor `i`, `kernelHom (d_a(s, t)) = 1`. The projection kills the root points of `a` and of
  `-a`, which belongs to the same factor
  (`SimplyConnectedAlmostSimpleProduct.projection_rationalPoint_eq_one`,
  `rootDatumFactorIndex_reflection`).

## Source

The commutator description of root generators, and the lifting of relations to a central
extension through commutators with torus elements, follow Robert Steinberg, *Lectures on Chevalley
Groups*, AMS 2016 (registered as `steinberg-2016-lectures-chevalley-groups`), Chapter 7, proof
of Theorem 10, steps (2)–(3), printed p. 50. There `ϕx_α(ct)` is defined as the commutator of
lifts of `h_α(a)` and `x_α(t)`, with `c = a² - 1`. The torus defects and the bilinearity of
Milnor symbols are those of Matsumoto's description of the kernel: H. Matsumoto, *Sur les
sous-groupes arithmétiques des groupes semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2
(1969), 1–62 (registered as `matsumoto-1969-sous-groupes-arithmetiques`): the Steinberg
cocycle at a root, printed pp. 25–26 (PDF pp. 26–27), and Corollary 5.11, printed pp. 30–31
(PDF pp. 31–32).
