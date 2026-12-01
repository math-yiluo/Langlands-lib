# Koszul exactness for contractions by two relatively prime maps

Let `P` be a module sheaf on a scheme `X` with a frame around every point (for example the
inverse `L⁻¹` of a line bundle `L`), write `Pⁿ` for `tensorPow P n`, and let
`g : Pᵃ ⟶ 𝒪_X`, `g' : Pᵇ ⟶ 𝒪_X`. With `P = L⁻¹` these are global sections of `Lᵃ` and
`Lᵇ`, and the contractions `contractTo` of the module `PowerContraction` are multiplication
by them. For exponents with `n = a + m₁ = b + m₂`, `m₁ = b + k`, `m₂ = a + k` this file
studies the Koszul complex

`0 ⟶ Pⁿ ⟶ P^m₁ ⊞ P^m₂ ⟶ Pᵏ`,  `s ↦ (g s, g' s)`,  `(y, z) ↦ g' y − g z`,

and proves that it is exact when, at every point, the local equations of `g` and `g'` are
relatively prime in the factorial local ring. The consequence is that, if `Γ(X, Pᵏ) = 0`, a
class of `H¹(X, Pⁿ)` killed by both contractions is zero. This is a step of the Library's
proof of Enriques–Severi–Zariski vanishing (`H¹(X, L⁻ᵐ) = 0` for `m ≫ 0`; Stacks Project,
Lemma 33.48.2, tag 0FD8), which works on `X` itself; the Stacks proof instead embeds `X` in
projective space and argues there with multiplication by single sections. The step and its formulation with morphisms to `𝒪_X` and frames are
internal to the Library; the Koszul complex of two elements without common factor is standard
commutative algebra.

## Hypotheses

- `hP`: every point of `X` lies in an open `W` carrying a frame `e` of `P`
  (`Scheme.Modules.IsFrameOn e W`).
- `hUFD`: every stalk `𝒪_{X,x}` is a `UniqueFactorizationMonoid`.
- `hrel`: for every frame `e` of `P` on an open `W` and every `x ∈ W`, the germs at `x` of
  the coefficients `coeff g e = g(eᵃ)` and `coeff g' e = g'(eᵇ)` are relatively prime
  (`IsRelPrime`).

## Local algebra

- `exists_eq_mul_of_isRelPrime`: in a factorial commutative ring, if `G` and `H` are
  relatively prime and `c₁ H = c₂ G`, then `c₁ = t G` and `c₂ = t H` for some `t` (if
  `G = 0`, `H` is a unit; otherwise `G ∣ c₁` because `G ∣ c₁ H`, and cancel `G`).
- `eq_zero_of_isRelPrime`: in a factorial domain, `c G = 0 = c H` with `G`, `H` relatively
  prime forces `c = 0`.
- `exists_res_eq₂`: two equalities of germs at `x` hold on one neighbourhood of `x`.
- `exists_local_mul`: the sheaf version of the first lemma: if `c₁ H = c₂ G` over `W` and the
  germs of `G`, `H` at `x` are relatively prime, then on some neighbourhood of `x` there is a
  function `t` with `c₁ = t G` and `c₂ = t H` (apply the lemma in the stalk, lift `t` to a
  section by `exists_le_germ_eq`, and shrink the neighbourhood by `germ_eq`).
- `eq_zero_of_mul_eq_zero`: a function killed by `G` and `H` whose germs are relatively
  prime at every point is zero (`section_ext`).

## Restriction helpers

`res_res`, `ores_res` (composition of restrictions), `app_res` (naturality of a morphism of
module sheaves on sections), `eq_of_locally_eq` (sheaf condition), `isFrameOn_res` (a frame
restricts to a frame), `isFrameOn_bijective` (a frame gives a bijection `c ↦ c • e`),
`coeff_res` (coefficients commute with restriction), `contractTo_app_smul_powSection`
(`contractTo g n m (c • eⁿ) = (c g(eᵃ)) • eᵐ`), and for a biproduct of module sheaves
`biprod_eq_app` and `biprod_ext_app` (a section of `M ⊞ N` is determined by its two
components).

## Koszul complex

- `koszulLeft g g' h₁ h₃ : Pⁿ ⟶ P^m₁ ⊞ P^m₂` is `biprod.lift` of the two contractions, and
  `koszulRight g g' h₂ h₄ : P^m₁ ⊞ P^m₂ ⟶ Pᵏ` is `biprod.desc` of `contractTo g'` and
  `−contractTo g`.
- `koszulLeft_comp_koszulRight`: the composite is zero, by `contractTo_comm`;
  `koszulComplex` is the resulting short complex.
- `mono_koszulLeft`: `koszulLeft` is a monomorphism. It is checked on sections
  (`CechResolution.mono_of_app_injective`): near a point, a section `s` with both
  contractions zero is `c • eⁿ` for a frame `e`, so `c g(eᵃ) = 0 = c g'(eᵇ)`, hence `c = 0`
  by `eq_zero_of_mul_eq_zero`, and `s = 0` by the sheaf condition.
- `koszulComplex_exact`: the complex is exact at the middle, checked locally
  (`CechResolution.exact_of_locally`). Near a point, a section `(y, z) = (c_y • e^m₁, c_z • e^m₂)`
  in the kernel gives `c_y g'(eᵇ) = c_z g(eᵃ)`, hence near the point `c_y = t g(eᵃ)` and
  `c_z = t g'(eᵇ)` (`exists_local_mul`), and `t • eⁿ` maps to `(y, z)`.

## Cohomology

`relativeCohomology_one_eq_zero_of_contract`: for a morphism `f : X ⟶ Spec R`, if
`(relativeGlobalSections f).obj Pᵏ` is zero, then a class `x` of
`(relativeCohomology f 1).obj Pⁿ` whose images under the maps induced by `contractTo g n m₁`
and `contractTo g' n m₂` are zero is itself zero.

Proof. Let `κ = koszulLeft`, a monomorphism, and `Q` its cokernel. The exactness of the
Koszul complex makes the induced map `Q ⟶ Pᵏ` a monomorphism (`Exact.mono_cokernelDesc`);
the global sections functor preserves monomorphisms, so `Γ(Q) = 0`. The long exact sequence
of right derived functors of the short exact sequence `0 ⟶ Pⁿ ⟶ P^m₁ ⊞ P^m₂ ⟶ Q ⟶ 0`
(`rightDerived_exact₁` in degrees `0, 1`, with `R⁰Γ ≅ Γ`) shows that `H¹(κ)` is injective.
Finally `H¹(κ) x` has both components zero, because `κ ≫ biprod.fst` and `κ ≫ biprod.snd` are
the two contractions, so `H¹(κ) x = 0` by `biprod.total` and the additivity of `H¹`, and
`x = 0`.
