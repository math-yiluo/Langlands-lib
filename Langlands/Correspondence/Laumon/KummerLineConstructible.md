# The Kummer lines are constructible

The module `Langlands.Correspondence.Laumon.KummerLineConstructible` proves that the Kummer
line `kummerLine k ℓ n hζ₀ χ` of `Langlands.Correspondence.Laumon.TameFourier` is
constructible. Here `k` is a field, `ℓ` is a prime different from the characteristic of `k`
(Laumon's convention (0.1), p. 134), the coefficients are `Λ = Q̄_ℓ`, `n > 0`, `ζ₀ ∈ k` is a
primitive `n`-th root of unity and `χ : ℤ/n → Q̄_ℓ` is any character of
`μ_n(k) = ⟨ζ₀⟩ ≅ ℤ/n`. In Laumon 1987, Remarque (1.1.3.7), p. 140, the Kummer line
is the lisse sheaf `K_χ` of rank one on `𝔾_m`. Laumon's Lemme (1.4.3.1) and Proposition
(1.4.3.2), p. 150, use it as a constructible sheaf. The module establishes this for the Library's
definition of `K_χ`, the image of a character projector.

## Results

| Declaration | Statement |
| --- | --- |
| `isFinite_kummerCoverπ` | the Kummer covering `t ↦ tⁿ` of `𝔾_m` is finite |
| `isConstructibleModuleObject_kummerPushforward` | the pushforward `π_* Λ` of the coefficients along the Kummer covering is constructible |
| `noetherianSpace_fourierPuncturedLine` | `𝔾_m` is a Noetherian topological space |
| `isConstructibleModuleObject_kummerLine` | `K_χ` is a constructible module object |
| `boundedConstructible_kummerLine` | `K_χ`, placed in degree `0`, is a bounded constructible complex |

The three constructibility theorems assume that `k` is a field and that `ℓ` is a prime
different from its characteristic (`[Fact (ringChar k ≠ ℓ)]`). They hold for every character
`χ`, trivial or not, and `k` need not be finite. The finiteness of the covering needs only the
field `k` and `n > 0`, and the Noetherian statement needs only the field `k`.

## Proof

The Kummer covering `π` is the base change along `𝔾_m ⟶ Spec Γ(𝔾_m)` of the spectrum of the
monic extension `Γ(𝔾_m) ⟶ Γ(𝔾_m)[T]/(Tⁿ - x)`. So it is finite, hence proper and of finite
type. The unit module `Λ` on the covering is locally free, hence constructible, so the complex
`Λ[0]` is bounded constructible. Since `ℓ` is invertible in `k` and `𝔾_m` is of finite type over
`k`, proper pushforward preserves bounded constructible complexes
(`boundedConstructible_rightDerivedLowerStar_of_isProper_padicAlgClRingObj_of_finiteType`), so
`Rπ_* (Λ[0])` is bounded constructible. Its degree `0` cohomology is the underived pushforward
`π_* Λ`, which is `kummerPushforward` and is therefore constructible.

The Kummer line is the image of the endomorphism `kummerProjector` of `kummerPushforward`. In
an abelian category this image is the kernel of the cokernel map. On the Noetherian space `𝔾_m`,
kernels and cokernels of maps between constructible module objects are constructible
(`isConstructibleModuleObject_serre_padicAlgClRingObj`; Bhatt–Scholze, *The pro-étale topology
for schemes*, Lemma 6.8.7). Apply this first to the projector, whose cokernel is then
constructible, and then to the cokernel map `kummerPushforward ⟶ coker`, whose kernel is `K_χ`.
No closure under arbitrary subobjects or quotients is used. Finally a constructible module
object in degree `0` is a bounded constructible complex.
