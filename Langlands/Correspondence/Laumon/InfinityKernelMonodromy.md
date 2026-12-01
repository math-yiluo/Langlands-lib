# The local monodromy at `∞` of the Fourier kernel `Lψ(a x)`

Let `k` be a finite field with `q` elements, `ℓ` a prime different from the characteristic of
`k`, `ψ : k → ℚ̄_ℓ` an additive character and `a ∈ k`. This module proves
`infinityMonodromy_fourierFibreKernel`: the local monodromy
`infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0` at `∞` of the Fourier kernel `Lψ(a x)`
is a line on which `τ ∈ Gal(k((t))^sep/k((t)))`, `t = 1/x`, acts by
`artinSchreierCharacter k k ψ a τ = ψ(−a_τ)`, where `τ u = u + a_τ` for a root `u` of
`u^q − u = a/t`. This is the description of `Lψ(a x)` near `∞` in Laumon (1987),
Exemple (2.1.2.8) and the proof of Proposition (2.3.1.1). All declarations are in the namespace
`Langlands.Henniart.Laumon`.

## Monodromy of a pulled-back Artin–Schreier sheaf over a field

Variables: `K`, `Ω` fields with `IsSepClosure K Ω`, `Λ = Profinite.padicAlgClRingObj ℓ` with
`q` invertible in its global sections, `G` a lisse `ℓ`-adic sheaf on `Spec K`,
`h' : Spec K ⟶ 𝔸¹_k`, `φ : k →+* K`, `f ∈ K` with `h' = lineSpecPoint k φ f` (the point with
coordinate `f`, module `Langlands.Correspondence.Laumon.InfinityKernelPoint`), an isomorphism `α`
from the condensed model of `G` to `h'^* L_ψ`, where `L_ψ` is `condensedArtinSchreierSheaf Λ k`
of `ψ` composed with the constant sections `Profinite.PadicAlgCl.constRingHom`, and `u₀ ∈ Ω`
with `u₀^q − u₀ = f`.

- `fieldMonodromy_artinSchreier_of_root`: the stalk `LisseMonodromy.StalkSpace` of `G` at
  `fieldGeometricPoint K Ω` has dimension `1`, and every `σ ∈ Gal(Ω/K)` with
  `σ u₀ = u₀ + φ c`, `c ∈ k`, acts on it as `ψ(−c) • id`. Proof: the image `w` of `u₀` in the
  algebraic closure of `Ω` is a point of `𝔸¹_k` over the geometric point with
  `w ≫ (u ↦ u^q − u) = fieldGeometricPoint K Ω ≫ h'` (`lineSpecPoint_comp_artinSchreierMap`,
  `specMap_comp_lineSpecPoint`). The extension of `σ` to the algebraic closure fixes `K` and
  sends `w` to `w + φ c`, so it satisfies the hypothesis of the module
  `Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier`
  (`lineSpecPoint_comp_artinSchreierTranslation`, `fieldGaloisLift_algebraMap`), whose lemmas
  `finrank_stalkSpace_artinSchreier` and `fieldMonodromy_artinSchreier` give the two claims.
- `fieldMonodromy_artinSchreier_of_root_of_heq`: the same conclusion for a scheme `X` equal to
  `Spec K`, an adic sheaf `A` on `X` heterogeneously equal to `G`, a morphism `h' : X ⟶ 𝔸¹_k`
  heterogeneously equal to `lineSpecPoint k φ f`, and a character equal to `ψ` composed with the
  constant sections; the isomorphism `α` is given on `X`. Proof: substitute the equalities and
  apply the previous lemma. This form is applied with `X = puncturedEnd k .infinity`, which is
  `Spec (endField k)` by unfolding, so that the isomorphism supplied by
  `nonempty_infinityEndSheaf_fourierFibreKernel_iso` is used on the scheme it is stated on; the
  kernel then never compares the two unfolded forms (they carry different proof terms of
  `IsDomain k`).

## The Fourier kernel at `∞`

Variables: `k` finite, `ℓ` prime with `ringChar k ≠ ℓ`, `ψ`, `a ∈ k`.

- `infinityMonodromy_fourierFibreKernel_eq`: `infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0`
  is the restriction along `completionRestriction k` of the field monodromy representation of
  the lisse sheaf `infinityEndSheaf k ℓ (fourierFibreKernel k ℓ ψ a) 0` on the punctured end
  trait. Proof: the pullback is lisse by `infinityEndLisse`, so the definition of
  `infinityMonodromy` takes its first branch (`dite_eq_left`).
- `fieldMonodromy_infinityEndSheaf_fourierFibreKernel`: the stalk of that lisse sheaf at the
  geometric point of the end field is a line, and `completionRestriction k τ` acts on it as
  `ψ(−a_τ) • id`, with `a_τ = artinSchreierTranslation k k a τ`. Proof:
  `fieldMonodromy_artinSchreier_of_root_of_heq` with `K = endField k`,
  `Ω = endGenericClosure k`, `X = puncturedEnd k .infinity`, `φ = endFieldConstants k`,
  `f = a t⁻¹`; the isomorphism `α` is `nonempty_infinityEndSheaf_fourierFibreKernel_iso`, the
  point is `puncturedEndToLine_comp_homOfVector_linearFunction`, and the root `u₀` with its
  translations is `exists_endGenericClosure_artinSchreierRoot`. The integer `q` is a unit in the
  coefficients by `isUnit_card_condensed`.
- `finrank_eq_one_and_apply_of_eq_restrict`: a finite representation `A` of `H` equal to the
  restriction along `φ : H →* G` of a representation `ρ` of `G` on a line `V` on which each
  `φ h` acts as `χ h • id` is a line on which `h` acts as multiplication by `χ h`.
- `infinityMonodromy_fourierFibreKernel`: `infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0`
  has dimension `1` and `τ` acts on it as multiplication by `artinSchreierCharacter k k ψ a τ`,
  whose value is `ψ(−a_τ)` (`artinSchreierCharacter_apply`). Proof: the previous lemma, with
  `infinityMonodromy_fourierFibreKernel_eq` and
  `fieldMonodromy_infinityEndSheaf_fourierFibreKernel`.

## Instances

The global weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` are removed in this module, as in the
statement module `Langlands.Correspondence.Laumon.InfinityMonodromyProperties`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`: (1.1.3), pp. 138–139 (the sheaf
  `L_ψ` and the Galois action on it), Exemple (2.1.2.8), p. 154, and the proof of
  Proposition (2.3.1.1), pp. 158–159 (`Lψ(a x)` at `∞` is the Artin–Schreier line of
  `u^q − u = a/t`).
