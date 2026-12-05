# Kottwitz's archimedean factor `N_∞ = n` for the Harris signatures

Module `Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactor`, namespace
`Langlands.Shimura.KottwitzReal`. It contains one proposition,
`HarrisArchimedeanFactorStatement`, which it states and does not prove.

## Setting

`D` is central simple unitary data of rank `n` over the CM extension `F/E`, with similitude
group `G` (`D.rationalInvolution`). `C` gives Harris's signatures: `(n − 1, 1)` at the
distinguished real place `C.distinguished` of `E` and definite at the others. `ρ` is an
algebraic representation of `G` on a module `W` over a field `L` with `L → ℂ`, and
`ξ = ℂ ⊗_L W` is the complex coefficient system. The objects below are those of the module
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`:

- `normOne D.rationalInvolution` is the slice `G₁ ⊆ G(ℝ)` where the multiplier has absolute
  value one;
- `RealRepresentation D C` is a real irreducible admissible representation of `G(ℝ)` with its
  `K_∞`-finite vectors, and `IsEquivalent` is its equivalence relation;
- `IsPacketMember D C ρ μ χ P` says that `P` is in the discrete-series packet `Π_∞` of `ξ`: an
  essentially discrete series (`IsDiscreteSeries μ`, phrased with a Haar measure `μ` on `G₁`)
  with central character `χ⁻¹` and the infinitesimal character of the contragredient `ξ^∨`;
- `HasCentralCharacter` says that the centre `Z(ℝ)` of `G(ℝ)` acts on `ξ` by `χ`;
- `componentCount D.rationalInvolution` is `|π₀(G(ℝ)/Z(ℝ))|`;
- `IsIrreducibleCoefficient D ρ` is the irreducibility of `ξ`.

## `HarrisArchimedeanFactorStatement`

Assume that `3 ≤ n` or that `E` has a real place other than `C.distinguished`, and that `ξ` is
irreducible. Let `μ` be a Haar measure on `G₁`, let `χ` be the central character of `ξ` and let
`packet : Fin m → RealRepresentation D C` be a list of pairwise inequivalent members of `Π_∞`
in which every member of `Π_∞` occurs up to equivalence. Then

`m · |π₀(G(ℝ)/Z(ℝ))| = n`.

The left side is Kottwitz's `N_∞ = |Π_∞| · |π₀(G(ℝ)/Z(ℝ))|`. The measure `μ` enters only
through the discrete-series condition of `IsPacketMember`.

## Origin

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), registered as `kottwitz-1992-lambda-adic-simple-shimura`. §3,
printed p. 659, defines `N_∞ = |Π_∞| · |π₀(G(ℝ)/Z(ℝ))|` in Lemma 3.2,
`tr π_∞(f_∞) = N_∞⁻¹ ep(π_∞ ⊗ ξ)`. The value `n` for the Harris signatures is derived as
follows. The packet `Π_∞` is indexed by the cosets of the real Weyl group in the complex Weyl
group (proof of Lemma 3.1, printed p. 659). The norm-one group over `ℝ` is a product of unitary
groups `U(p_τ, q_τ)` (printed p. 655). For the signatures `(n − 1, 1)` at one place and
`(n, 0)` or `(0, n)` at the others, the index is `binom(n, 1) = n`, so `|Π_∞| = n`. When
`3 ≤ n` or there is a second real place, every multiplier of `G(ℝ)` is positive: at a definite
place `g^* g = ν` is positive definite, and at the distinguished place with `n ≥ 3` a negative
`ν` would exchange the signatures `(n − 1, 1)` and `(1, n − 1)`. Then `G(ℝ)` is the product of
the positive scalars and the connected norm-one group, so `G(ℝ)/Z(ℝ)` is connected and
`N_∞ = n`. The same derivation is recorded in
`Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzHeckeTraceReduction.md`, section
"The factor `n`".
