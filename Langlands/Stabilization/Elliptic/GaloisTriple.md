# Elliptic data and triples over a number field, without sections

The module `Langlands.Stabilization.Elliptic.GaloisTriple` formulates the global elliptic
endoscopic data and endoscopic triples of Kottwitz, *Stable trace formula: cuspidal
tempered terms*, Duke Math. J. 51 (1984), §§7.1–7.6, for the matrix model
`MatrixLGroup Gal(F̄/F)` of the Galois form of the L-group. The datum is an
`ExtensionDatum` (module `Langlands.Stabilization.Elliptic.GaloisDatum`), a subgroup `𝓗`
of `ᴸG` over `Γ = Gal(F̄/F)` that need not have a homomorphic section over `Γ`. The triple
carries the L-group `ᴸH` of its quasi-split group as a second subgroup of
`GL_n(ℂ) × Γ`, with its own dual model.

## Source

Kottwitz (1984), §7.4, defines an endoscopic triple `(H, s, η)` for `G`: a quasi-split
connected reductive `F`-group `H`, an element `s ∈ Z(Ĥ)` and an embedding `η : Ĥ → Ĝ` of
complex groups such that

- (7.4.1) `η(Ĥ)` is the identity component of the centralizer of `η(s)` in `Ĝ`;
- (7.4.2) the `Ĝ`-conjugacy class of `η` is fixed by `Γ`;
- (7.4.3) the image of `s` in `Z(Ĥ)/Z(Ĝ)` is fixed by `Γ`, and its image in
  `π₀([Z(Ĥ)/Z(Ĝ)]^Γ)` lies in `𝔎(H/F)`.

By §7.5, an isomorphism `(H₁, s₁, η₁) → (H₂, s₂, η₂)` is an `F`-isomorphism
`α : H₁ → H₂` such that (7.5.1) `η₁` and `η₂ ∘ α̂` are `Ĝ`-conjugate and (7.5.2) the
elements of `𝔎` defined by `s₁` and `s₂` correspond. By §7.6 a triple determines a
datum `(η(s), ρ)`, every datum arises from a triple, the isomorphisms of triples modulo
inner automorphisms of `H₂` correspond bijectively to the isomorphisms of data modulo
`Ĥ₂`, and (7.6.1) `A(H, s, η) ≅ A(η(s), ρ)`. A triple is elliptic when its datum is.

The embedding `η` concerns only the connected dual groups. Kottwitz does not ask the
subgroup `𝓗` of `ᴸG` attached to the datum to be isomorphic to `ᴸH`, and it need not be.
For the L-group of the quasi-split unitary group in two variables over a number field,
`Langlands.Stabilization.Elliptic.UnitaryNonsplit.exists_galois_nonsplit` gives a
`GaloisEllipticDatum` with trivial cocycle whose subgroup `𝓗` has no homomorphic section
over `Γ`. The same theorem gives a separate subgroup of `GL₄(ℂ) × Γ` with the same dual
group, the same outer action on it, and a section, as `ᴸH = Ĥ ⋊ Γ` always has.

The module `Langlands.Stabilization.Elliptic.NonsplitExample` gives, for `PGL₂`, an
elliptic `ExtensionDatum` without a section. It is not a `GaloisEllipticDatum` for
`W₀ = Gal(ℚ̄/K)` with `K` imaginary quadratic: a complex conjugation `τ` in the
decomposition group at the real place lies outside `W₀`, so the cocycle takes the value
`-1` at `τ`. But `(1, τ)` lies in the L-group `SL₂(ℂ) × Γ`, so `IsLocallyTrivialAt` would
require the value `1` there, and `real_lift` fails. Equivalently, `Γ` acts trivially on
`Z(SL₂(ℂ)) = μ₂`, so every coboundary is trivial.

## The datum

`GaloisEllipticDatum F L` consists of an `ExtensionDatum L` with

- `elliptic`, Kottwitz's condition of §7.3;
- `finite_lift` and `real_lift`: the cocycle of the datum is locally trivial
  (`IsLocallyTrivialAt`) at every finite place and every real place, through the
  decomposition groups of the standard place embeddings. At complex places the
  decomposition group is trivial. This is the local triviality in (7.1.2).

`GaloisEllipticDatum.IsIso A B x` is the isomorphism of data on the dual side, conditions
(7.2.1), (7.2.2) and (7.3.1): `x ∈ Ĝ`, `x 𝓗_A x⁻¹ = 𝓗_B` and `x s_A x⁻¹ ∈ Z(Ĝ) s_B`.
By `isIso_iff` it is `ExtensionDatum.IsEquivalence`.

## The triple

`GaloisEllipticTriple F L` extends `GaloisEllipticDatum F L` by

- `H` with `quasiSplit : IsQuasiSplit H`;
- `galoisGroup`, a subgroup of `GL_n(ℂ) × Γ`, and `connected`, connectedness of its
  fibre over `1`, so that `galoisL A = ⟨n, galoisGroup, connected⟩` is a
  `MatrixLGroup`; this is `ᴸH`;
- `dual_eq`: the dual group of `galoisL A` equals the dual group `Ĥ = 𝓗 ∩ Ĝ` of the
  datum. Thus `η` is the inclusion of `Ĥ` into `Ĝ`, and (7.4.1) is the condition
  `dual_eq` of the datum, with `s` the element of the datum;
- `outer`: for every `x ∈ 𝓗` over `σ` there are `g` with `(g, σ) ∈ galoisGroup` and
  `h ∈ Ĥ` such that `x.1 y x.1⁻¹ = (g h) y (g h)⁻¹` for all `y ∈ Ĥ`. The action of `σ`
  on `Ĥ` given by `ᴸH` and the action given by `𝓗` agree modulo inner automorphisms of
  `Ĥ`; this is (7.4.2) read through the datum, and it says that the outer action `ρ` of
  the triple is that of the datum;
- `model : DualModel F H (galoisL A)`, the identification of `galoisL A` with the L-group
  of `H`, including its root datum and its section over `Γ`.

Condition (7.4.3) is carried by the datum: its `conj` and its local triviality fields.

The L-group `ᴸH` lies in the same `GL_n(ℂ)` as `ᴸG`, but `galoisGroup` need not lie in
`L.group`. This loses no generality. Each pinned automorphism `θ = ρ_H(σ)` of `Ĥ`
differs from conjugation by the matrix coordinate of a lift of `σ` in `𝓗` by an inner
automorphism of `Ĥ`, so the representation `ℂⁿ ∘ θ` of `Ĥ` is isomorphic to `ℂⁿ`.
Write `ℂⁿ = ⊕_λ V_λ ⊗ M_λ` with `V_λ` a fixed standard model of the irreducible
representation of highest weight `λ`, with a fixed highest weight vector, and `M_λ` its
multiplicity space. A pinned automorphism `θ` preserves the pinned Borel subgroup and
torus, so it permutes the highest weights, and `ℂⁿ ∘ θ ≅ ℂⁿ` shows that the
multiplicity spaces of `λ` and of its image under `θ` have the same dimension. On each
orbit of the finite image of `Γ` in `Aut(Ĥ)` on the highest weights, identify all
multiplicity spaces with that of one chosen weight of the orbit, and let `θ` act on
multiplicity spaces through these identifications. Normalize the intertwiners between
`V_λ ∘ θ` and the standard model of its highest weight so that they send the fixed
highest weight vector to the fixed highest weight vector; by Schur's lemma these
normalized intertwiners compose. The resulting intertwiners of `ℂⁿ` then compose like
the automorphisms `θ`, which gives a continuous homomorphism
`Γ → GL_n(ℂ)` realizing the pinned action and hence an embedding of `Ĥ ⋊ Γ` into
`GL_n(ℂ) × Γ` over `Γ`. This argument is not
formalized here: the existence of a triple over each datum is a conclusion of
`GaloisEllipticTripleStatement`, which this module states and does not prove.

The subgroup `galoisGroup` is determined by the outer action only up to the choice of
the matrices realizing it. Multiplying them by elements of the centralizer of `Ĥ` in
`GL_n(ℂ)`, compatibly with the group law, gives other subgroups with the same dual group
and the same outer action, and these need not be conjugate under `Ĥ`. For instance, if
`Ĥ` is trivial, any continuous homomorphism `Γ → GL_n(ℂ)` gives one. `Realizes` tests an
isomorphism only on the embedded dual tori, so this freedom does not affect it.

### Isomorphisms of triples

`Realizes A B e x`, `IsIso A B e`, `Equivalent A B` and `InnerRelated A B e e'` have the
same texts as for `EllipticTriple` in `Langlands.Stabilization.Elliptic.EllipticTriple`,
with the dual models of the two triples now on `galoisL A` and `galoisL B`:

- `Realizes A B e x`: `x` is an isomorphism of the data, and for every choice `b` of a
  maximal torus of `A.H` there are a choice `c` for `B.H` and an isomorphism `f` of the
  tori compatible with `e`, such that `Int(x)` composed with the embedding of the dual
  torus of `b` agrees, up to conjugation by some `y ∈ Ĥ_B`, with the embedding of the
  dual torus of `c` pulled back along `f`. This is (7.5.1), checked on maximal tori;
  (7.5.2) is contained in the condition on `s` in `IsIso` of the data.
- `IsIso A B e` is `∃ x, Realizes A B e x`, and `Equivalent A B` is `∃ e, IsIso A B e`.
- `InnerRelated A B e e'`: after base change to `F̄`, `e'` is `e` followed by the inner
  automorphism of a point of `B.H`.

### Results

- `embed_mem_dual`: the embedded dual tori of the model lie in `Ĥ`.
- `exists_lift_embed b σ`: for each choice `b` and each `σ ∈ Γ` there is `g` with
  `(g, σ) ∈ 𝓗` whose conjugation acts on the embedded dual torus of `b` as `σ` acts on
  its cocharacter lattice. The proof takes any lift `x` of `σ` in `𝓗`, the element
  `(g', σ)` of `galoisGroup` provided by the dual model, which acts on the dual torus in
  this way, and the elements `y`, `h` of `outer`. The element `k = h⁻¹ y⁻¹ g'` lies in
  `Ĥ`, so `x.1 k` is again the matrix coordinate of a lift of `σ` in `𝓗`, and
  `outer` turns conjugation by `x.1 k` into conjugation by `g'` on `Ĥ`. The lift
  depends on `σ` and is not claimed to be multiplicative.

## The statement

`GaloisEllipticTripleStatement` is the elliptic case of §7.6. For a quasi-split `G` with
a dual model on `L`:

- every `D : GaloisEllipticDatum F L` has finite `D.D.Out` and is the datum of some
  `GaloisEllipticTriple`;
- for triples `A`, `B`, every isomorphism `x` of their data is realized by some
  `e : A.H ≅ B.H`;
- if `e` is realized by `x` and `e'` by `x'`, then `e` and `e'` are inner related exactly
  when `x' x⁻¹ ∈ outKernel` of the datum of `B`.

The last two clauses give the bijection of §7.6 between isomorphisms of triples modulo
inner automorphisms and isomorphisms of data modulo `Ĥ`, and with `A = B` the isomorphism
(7.6.1). The module states this proposition and does not prove it.

## Comparison with the split formulation

`EllipticDatum` and `EllipticTriple` in `Langlands.Stabilization.Elliptic.EllipticTriple`
ask the datum to be an `EndoscopicDatum`, which has a continuous homomorphic section, and
use the datum's own subgroup as `ᴸH`.

- `EllipticDatum.toGalois` sends such a datum to `ExtensionDatum.ofSplit` of its
  endoscopic datum, with the same ellipticity and local triviality proofs
  (`toGalois_D`); `toGalois_isIso_iff` holds by definition.
- `EllipticTriple.toGalois` keeps `H`, the model and the subgroup: `galoisGroup` is the
  subgroup of the datum (`toGalois_galoisGroup`), and `outer` holds with `g = x.1` and
  `h = 1`. The lemmas `toGalois_realizes_iff`, `toGalois_isIso_iff`,
  `toGalois_equivalent_iff` and `toGalois_innerRelated_iff` hold by definition, and
  `toGalois_outKernel` identifies the two `outKernel` subgroups.

The structure `EllipticDatum` also records the cocycle `a` of its `EndoscopicDatum` as a
field. `GaloisEllipticDatum` keeps only the cocycle of the `ExtensionDatum`.
