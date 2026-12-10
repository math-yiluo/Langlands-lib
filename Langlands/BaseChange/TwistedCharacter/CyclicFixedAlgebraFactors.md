# Simple factors of the twisted fixed algebra paired with the matrix factors of a commutant

Let `E / F` be a cyclic extension of degree `l` with generator `σ`, let `δ ∈ GL_n(E)` and let
`x ∈ GL_n(F)` be semisimple with `a⁻¹ N(δ) a = x`, where `N(δ) = δ σ(δ) ⋯ σ^{l-1}(δ)`. Let `eA`
identify the commutant of `x` with `∏ᵢ M_{dᵢ}(Kᵢ)`. The twisted fixed algebra `T` of `δ` (the
matrices `X ∈ M_n(E)` with `δ σ(X) δ⁻¹ = X`) is an `F`-form of the commutant of `x`; this module
splits it into simple factors paired with the factors `M_{dᵢ}(Kᵢ)`.

## Main declarations

- `centerAlgEquiv`: isomorphic algebras have isomorphic centres.
- `LiftedTwistedFixed`: the twisted fixed algebra of `δ`, lifted to the universe of `F`.
- `liftedFixedScalarEquiv`: the scalar extension isomorphism `E ⊗ T ≅ E ⊗ ∏ᵢ M_{dᵢ}(Kᵢ)`,
  conjugation by the norm conjugator `a` followed by `eA` (built from the Library's
  `cyclicAssociatedCentralizerEquiv`).
- `liftedFixedCenterEquiv`: the identification of the centre of `T` with the centre of
  `∏ᵢ M_{dᵢ}(Kᵢ)`; it is the restriction of the scalar extension isomorphism
  (`liftedFixedCenterEquiv_tmul`).
- `TwistedFixedFactor`: the simple factor of `T` paired with `M_{dᵢ}(Kᵢ)`. It is a
  finite-dimensional central simple `Kᵢ`-algebra (instances `finiteDimensional_twistedFixedFactor`,
  `isCentral_twistedFixedFactor`, `isSimpleRing_twistedFixedFactor`) of dimension `dᵢ²`
  (`finrank_twistedFixedFactor`) and reduced degree `dᵢ` (`reducedDegree_twistedFixedFactor`).
- `exists_common_subfield_twistedFixedFactor`: over nonarchimedean local fields `Kᵢ`, one field of
  degree `dᵢ` over `Kᵢ` embeds in both `M_{dᵢ}(Kᵢ)` and the paired factor.

## Proofs

The paired factors and their properties come from the Library's general construction of paired
factors of two algebras with isomorphic scalar extensions and compatibly identified centres
(module `PairedFactorCommonSubfield`, `exists_common_subfield_pairedFactor`, which also gives the
common subfield over local fields). The reduced degree follows from the dimension `dᵢ²` and the
splitting chart of a central simple algebra.

## Origin

For semisimple `x = N(δ)`, the twisted centralizer of `δ` is an inner form of the centralizer of
`x` (J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §1). A central simple algebra of degree `d` over a local field
contains every field extension of degree `d` (local class field theory).
