# Regular elements whose centralizer lies in the kernel of `κ ∘ det` come from `GL_m(E)`

The module `Langlands.BaseChange.KappaTrivialCentralizerRestrictionStatement` states, as the
proposition `KappaTrivialCentralizerRestrictionStatement.{u, v}`, the observation at the end of
Henniart–Herb 3.9: a regular semisimple element of `GL_n(F)` whose centralizer lies in the
kernel of `κ ∘ det` is conjugate to an element of `GL_m(E)` embedded in `GL_{md}(F)`, where
`n = md`. The module states this and does not prove it.

## Notation (Library)

- `IsCyclicAlgebra σ d` (module `Langlands.BaseChange.Norm`): `E` is a finite reduced
  `F`-algebra of dimension `d`, `σ` has order `d` and the fixed points of `σ` are `F`. Here `E`
  is a field, so `E/F` is a cyclic extension of degree `d` with generator `σ`.
- `LocalClassField.normSubgroup F E` (module `Langlands.ClassFieldTheory.Local.Norms`): the
  subgroup `N_{E/F}(E^×)` of `F^×`.
- `IsRegularSemisimple γ` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `γ` is separable. `glCentralizer γ` (module
  `Langlands.BaseChange.OrbitalIntegral`): the centralizer of `γ` in `GL_n(F)`.
- `restrictionEmbedding b m : GL_m(E) →* GL_{md}(F)` (module
  `Langlands.BaseChange.CyclicInductionTransfer`): Henniart–Herb's embedding (their 3.1),
  induced by the identification of `E` with `F^d` through the `F`-basis `b` of `E`.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero and `E : Type v` a
nonarchimedean local field that is a finite-dimensional `F`-algebra with its module topology,
with `σ : E ≃ₐ[F] E` such that `IsCyclicAlgebra σ d`. Let `κ : Fˣ →* Circle` be a homomorphism
whose kernel is `LocalClassField.normSubgroup F E`. Then:

1. for every `n` and every regular semisimple `γ ∈ GL_n(F)` with `κ (det c) = 1` for every `c`
   in the centralizer of `γ`, `d` divides `n`;
2. for every `m`, every `F`-basis `b : Module.Basis (Fin d) F E` of `E` and every regular
   semisimple `γ ∈ GL_{md}(F)` with `κ (det c) = 1` for every `c` in the centralizer of `γ`,
   there are `g ∈ GL_{md}(F)` and `h ∈ GL_m(E)` with `g⁻¹ γ g = restrictionEmbedding b m h`.

No continuity of `κ` is assumed; only its kernel enters.

## Sources and correspondence

- Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-Archimedean fields)*, Duke
  Math. J. 78 (1995), `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`, end of 3.9, printed
  pp. 143–144 (PDF pages 13–14): for `γ ∈ G'` (the regular set) whose centralizer `G_γ` is
  contained in the kernel `G₀` of `κ`, `γ` is conjugate to an element of `H ∩ G'`, where
  `H = GL_m(E)` is embedded in `G = GL_n(F)`. Their argument is the one sketched below.
- Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en caractéristique non
  nulle* (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`, III.2.3, Remarque (1),
  printed p. 141: for `γ ∈ G_reg`, `T_γ ⊆ ker(κ)` if and only if the semisimple `F`-algebra
  `F[γ]` is a product of extensions of `E`, and then `γ` is conjugate in `G` to an element of
  `H`, citing Henniart–Herb.

Henniart–Herb state the conclusion for `n = md` with their fixed embedding of `H` in `G`. The
statement here also records that `d ∣ n` is forced, and quantifies over every `F`-basis of `E`,
which changes the embedding only by conjugation in `GL_{md}(F)`.

## Why it is true (sketch)

The following outline is explanation only; the module proves nothing.

Since `γ` is regular semisimple, `F[γ]` is a product of fields `F_i` with `Σ [F_i : F] = n`,
`F^n` is a free `F[γ]`-module of rank one, and the centralizer of `γ` is `F[γ]^× = Π F_i^×`,
on which `det` is the product of the norms `N_{F_i/F}`. If `κ ∘ det` is trivial on it, then
`N_{F_i/F}(F_i^×) ⊆ ker κ = N_{E/F}(E^×)` for every `i`. By local class field theory (the norm
group of `F_i` is that of its maximal abelian subextension, and norm groups reverse inclusion of
abelian extensions), `E` embeds in `F_i` over `F`. So `d = [E : F]` divides every `[F_i : F]`
and hence `n`, and the embeddings `E → F_i` make `F^n` a vector space over `E` of dimension
`m = n/d` on which `γ` acts `E`-linearly. An `E`-basis of `F^n`, combined with `b`, gives an
`F`-basis of `F^n` in which `γ` is `restrictionEmbedding b m h` for the matrix `h` of `γ` over
`E`.
