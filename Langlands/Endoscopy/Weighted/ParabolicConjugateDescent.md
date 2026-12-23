# Rational descent of a parabolic conjugate of a cocharacter

Module `Langlands.Endoscopy.Weighted.ParabolicConjugateDescent`, namespace
`Langlands.Endoscopy.Weighted.GradedNilpotent`.

## Setting

Let `k` be a field with separable closure `L` (`[IsGalois k L] [IsSepClosed L]`). Let
`incl : H ⟶ G` be a homomorphism of group schemes over `k`, where `H` is connected reductive and
`G` is affine. Assume that the base change `incl_L` is a monomorphism of schemes. Let `φ` be a
cocharacter of `G_L`, and write `P(φ)` for its dynamic parabolic.

## Main result

`exists_cocharacter_baseChange_mem_parabolicConjugateFamily`. Assume:

- every Galois transport of `φ` equals `Int(g_σ) ∘ φ` for some `g_σ ∈ P(φ)(L)`;
- some cocharacter `ψ` of `H_L` satisfies `incl_L ∘ ψ = Int(g) ∘ φ` for some `g ∈ P(φ)(L)`.

Then there is a cocharacter `χ` of `H` defined over `k` whose base change `χ_L` has the same
property: `incl_L ∘ χ_L = Int(g) ∘ φ` for some `g ∈ P(φ)(L)`.

The set of such `ψ` is `parabolicConjugateFamily incl φ`. The theorem applies the Library's
optimal-descent lemma `Langlands.GroupScheme.exists_cocharacter_baseChange_mem_of_optimal_properties`
to this family. That lemma works as follows. All members of the family have one common parabolic,
which is Galois-stable. Its Galois descent therefore contains a maximal torus defined over `k`, and
the unique member of the family in that torus is Galois-invariant.

## The three hypotheses of the optimal-descent lemma

- `parabolicConjugateFamily_stable`. If `ψ` is in the family and `p ∈ P_H(ψ)(L)`, then
  `Int(p) ∘ ψ` is in the family. The image of `p` lies in `P(Int(g) ∘ φ)`, so
  `mul_mem_parabolic_of_mem_parabolic_comp_innerIso` puts `incl(p) g` in `P(φ)`.
- `parabolicConjugateFamily_galois`. The family is Galois-stable. Transport commutes with
  `incl_L` (`transportCocharacter_naturality`) and with inner automorphisms
  (`transportCocharacter_comp_innerIso`, which conjugates the point by `σ`). The transport of
  `Int(g) ∘ φ` is therefore `Int(σ(g) g_σ) ∘ φ`. The point `σ(g)` lies in the transported
  parabolic `P(σφ) = P(Int(g_σ) ∘ φ)`, by `parabolic_transportCocharacter_eq_descentTransport`
  and `rationalConjugate_mem_galoisTransport_iff`. So `σ(g) g_σ ∈ P(φ)`.
- `parabolicConjugateFamily_uniq`. A maximal torus `i : T ⟶ H_L` carries at most one member of
  the family. If `incl_L ∘ i ∘ ν₁ = Int(g₁) ∘ φ` and `incl_L ∘ i ∘ ν₂ = Int(g₂) ∘ φ`, then
  conjugation by `g₂ g₁⁻¹` carries the first cocharacter of `G_L` to the second. Moreover
  `g₂ g₁⁻¹ ∈ P(Int(g₂) ∘ φ)` (by `Dynamic.mem_parabolic_conj`). The torus lemma below then makes
  the two cocharacters equal in `G_L`. Since `incl_L` and the closed immersion `i` are
  monomorphisms, `ν₁ = ν₂`.

## Auxiliary results

- `groupHom_comp_eq_of_innerIso_comp_eq_of_mem_parabolic` (over any field, `G` separated). Take
  two cocharacters `ν₁, ν₂` of a torus `i : T ⟶ G`. Suppose they are conjugate by a rational point
  `g` of `P(i ∘ ν₂)`. Then they are equal. The proof projects `g` to the centralizer of `i ∘ ν₂`
  by the limit map of the dynamic parabolic. Conjugation by this projection still carries `i ∘ ν₁`
  to `i ∘ ν₂`. The projection commutes with the image of `T`, so it fixes `i ∘ ν₁`.
- `mul_mem_parabolic_of_mem_parabolic_comp_innerIso`. If `g ∈ P(φ)` and `x ∈ P(Int(g) ∘ φ)`, then
  `x g ∈ P(φ)`.
