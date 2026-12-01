# Sections of a line bundle as maps from an inverse to the structure sheaf

Let `M` and `Q` be module sheaves on a scheme `X` and `ε : M ⊗ Q ⟶ 𝒪_X` a pairing. A global
section `t` of `M` gives the map

`pairingContraction ε t : Q ⟶ 𝒪_X`,  `q ↦ ε(t ⊗ q)`,

defined as `Q ≅ 𝒪_X ⊗ Q ⟶ M ⊗ Q ⟶ 𝒪_X` (inverse left unitor, then `sectionHom M t ⊗ 𝟙`,
then `ε`). For a line bundle `L` with inverse `P`, `M = Lⁿ`, `Q = Pⁿ` and `ε` the pairing
`tensorPowInverseIso`, this identifies a section of `Lⁿ` with a map `Pⁿ ⟶ 𝒪_X`, the form in
which the modules `PowerContraction`, `PowerContractionKoszul` and `PowerContractionLocus`
use sections. The file proves that the identification matches the loci where the sections
generate, and uses it to show that the inverse of an ample line bundle on a nonaffine integral
scheme with a field of global functions has no nonzero global sections. These are inputs to a
proof of Enriques–Severi–Zariski vanishing (`H¹(X, L⁻ᵐ) = 0` for `m ≫ 0`; Stacks Project,
Lemma 33.48.2, tag 0FD8). The constructions and the vanishing of sections are internal to
the Library; the vanishing is a variant of the standard fact that on a proper integral scheme
a line bundle and its inverse both have nonzero global sections only when the bundle is
trivial (the product of the two sections is a nonzero, hence invertible, global function).

## Frames and pairings

- `tensorLeftUnitor_pureSection`: the left unitor sends the pure tensor `a ⊗ m` (the image
  `pureSection` of `a ⊗ m` in the sheaf tensor product) to `a • m`; `tensorLeftUnitor_inv_app`
  gives the inverse, `m ↦ 1 ⊗ m`. These are the left-hand versions of the Library's
  `tensorRightUnitor_pureSection`, with the same proof.
- `pairingContraction_app`: on sections over `W`, `q ↦ ε(t|_W ⊗ q)`.
- `isUnit_of_isFrameOn`: a frame of `𝒪_X` over `W` is a unit of `Γ(X, W)` (some `c` satisfies
  `c • u = 1`).
- `isUnit_pairing`: if `ε` is an isomorphism, the pairing `ε(f ⊗ q)` of frames `f` of `M` and
  `q` of `Q` over `W` is a unit: `f ⊗ q` is a frame (`isFrameOn_tsec`), isomorphisms carry
  frames to frames (`IsFrameOn.map_iso`), and frames of `𝒪_X` are units.
- `isFrameOn_unit_smul`: a unit multiple of a frame is a frame.

## Trivialization opens

`mem_trivializationOpen_iff_isUnit`: let `f` be a frame of `M` on `V`, `x ∈ V` and
`t|_V = c • f`. Then `x` lies in the trivialization open of `t` if and only if the germ of `c`
at `x` is a unit.

- If `x` lies in the trivialization open, then `t` is a frame on its intersection `U` with `V`
  (`frame_of_trivializesOn`), so `a • t|_U = f|_U` for some `a`; then `a c|_U = 1` because `f`
  is a frame, and `c|_U` is a unit.
- If the germ of `c` is a unit, then `x` lies in the basic open `D` of `c`, where `c` is a
  unit, so `t|_D = c|_D • f|_D` is a frame on `D` and `D` lies in the trivialization open
  (`le_trivializationOpen_of_frame`).

`nonvanishing_pairingContraction`: let `P` and `M` have frames around every point and let
`ε : M ⊗ Pⁿ ≅ 𝒪_X`. Then the nonvanishing locus of `pairingContraction ε.hom t` is the
trivialization open of `t`. Near a point `x`, take frames `e` of `P` and `f` of `M` on a
common open and write `t = c • f` there. The coefficient of the contraction on `e` is
`ε(c f ⊗ eⁿ) = c · ε(f ⊗ eⁿ)`, the product of `c` with a unit, so its germ at `x` is a unit
exactly when the germ of `c` is.

## Global sections of inverses of ample line bundles

`globalSections_eq_zero_of_isAmple`: let `X` be integral and not affine, with every nonzero
global function a unit (`hΓ`), let `L` be ample, and let `Q` be a module sheaf with frames
around every point and an isomorphism `eQ : L ⊗ Q ≅ 𝒪_X`. Then every global section `t` of
`Q` is zero.

Proof. Suppose `t ≠ 0`. By the sheaf property there are a point `x` and a frame `e` of `Q` on
an open `W ∋ x` with `t|_W = c • e` and `c ≠ 0`. By ampleness there is a section `s` of some
`Lⁿ` with `x ∈ X_s` and `X_s` affine. Let `g = pairingContraction s : Qⁿ ⟶ 𝒪_X` (with the
pairing `tensorPowInverseIso L Q eQ n`), whose nonvanishing locus is `X_s`, and let `φ` be the
global function `g(tⁿ)`. On any open with `t = c' • e'` for a frame `e'`, `φ` restricts to
`c'ⁿ · g(e'ⁿ)`. At `x` the germ of `g(eⁿ)` is a unit and that of `c` is nonzero
(`germ_injective_of_isIntegral`), and the local ring is a domain, so `φ ≠ 0`; hence `φ` is a
unit. Then on every frame `e'` the coefficient `g(e'ⁿ)` divides the unit `φ|`, so every point
lies in the nonvanishing locus of `g`, that is, `X_s = X`, and `X` would be affine.

`inverse_tensorPow_globalSections_eq_zero`: under the same hypotheses on `X` and `L`, the
`k`-th tensor power of `L.inverse` has no nonzero global sections for `k > 0`. Apply the
previous theorem to the ample line bundle `Lᵏ` (`positiveTensorPowerAmple`), to
`Q = (L⁻¹)ᵏ`, whose frames are the powers `powSection e k` of frames of `L⁻¹`, and to the
pairing `tensorPowInverseIso L L⁻¹ L.tensorInverseIso k`. Frames of tensor powers of a line
bundle come from `tensorPow_isLocallyFreeRankOne` (`exists_isFrameOn_tensorPow`).
