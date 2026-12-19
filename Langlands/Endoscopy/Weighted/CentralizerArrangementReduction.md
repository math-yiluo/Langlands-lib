# The root arrangements of the centralizer descent from their inputs

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.3, pp. 142–143, with the normalization of §1, p. 120. There
the root systems of `G̃` (relative to `A_M̃`) and of the connected centralizer
`D` (relative to `A_R`) are placed in one Euclidean space by a single
invariant form on cocharacters. The module carries this out in Lean, from the
five propositions stated in
`Langlands.Endoscopy.Weighted.CentralizerArrangementInputs`.

The module proves `CentralizerArrangementStatement` (from
`Langlands.Endoscopy.Weighted.CentralizerArrangement`) under those five
propositions taken as hypotheses. It does not prove the five propositions.

## Lemmas on forms

Notation: `V A` is \(\mathbb R\otimes_{\mathbb Z} X_*(A)\) for a commutative
group scheme `A` over a field `k`.

- `bilinForm_eq_of_tmul` (polarization): two symmetric real bilinear forms on
  `V A` that take the same value \(\beta(\nu,\nu)\) at every `1 ⊗ ν`, for `ν` a
  cocharacter of `A`, are equal. The proof evaluates at `ν + κ` to get equality
  at every pair `(1 ⊗ ν, 1 ⊗ κ)` and concludes with
  `realCocharacter_linearMap_ext` twice.
- `groupHom_comp_assoc`: `CommGroupScheme.groupHom (a ≫ b) ≫ c` equals
  `CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom b ≫ c`.
- `bilinForm_normalizerAction`: let `i : A.toGrp ⟶ G` be a monomorphism into
  a group scheme `G` with affine structure map, `j : G ⟶ G'` a homomorphism,
  and `Q` a real function on the cocharacters `(Gm).toGrp ⟶ G'` invariant under
  composition with every inner automorphism `G'.innerIso g` at a rational point
  `g`. A symmetric bilinear form `β` on `V A` with
  `β (1 ⊗ ν) (1 ⊗ ν) = Q (groupHom ν ≫ i ≫ j)` for every cocharacter `ν` is
  invariant under `normalizerAction i n` for every rational point `n` of the
  normalizer of `A` in `G`. By polarization it suffices to compare values at
  `1 ⊗ ν`. The point `n` acts on `ν` by composition with
  `normalizingAut i n`, and `isNormalizingPoint_normalizingAut` identifies
  `i` composed after it with `i` followed by conjugation by `n`.
  `innerIso_hom_comp` then moves the conjugation past `j`, where `Q` does not
  see it.

## The main theorem

`centralizerArrangement_of_inputs` takes as hypotheses
`TwistedCocharacterFormStatement`, `TwistedRootDatumStatement`,
`CentralizerRootDatumStatement`, `CentralizerCentralDirectionStatement` and
`CentralizerOrthogonalityStatement` and proves
`CentralizerArrangementStatement.{u, v, w, w'}`. Given the data of the
statement, the proof runs as follows.

1. **Form and root data.** From the first hypothesis it obtains a function
   `Q` on the cocharacters of `G`, invariant under conjugation and under the
   twist, that is given on every split torus with a monomorphism into `G` by
   a symmetric positive definite form. The second gives the torus `A_M̃`
   (`A₀'`, with `i'` into `G`), its relative root reflection data and its
   Levi torus data `L'`. The third gives the torus `A_R` (`A₀`, with `i₀`
   into the centralizer), its relative root reflection data, the Levi torus
   data `L₀` and the map `g` from the torus of `L'` to the torus of `L₀` with
   its compatibility. The forms `β'` on `V A₀'` and `β` on `V A₀` are those of
   `Q` for `i'` and for `i₀ ≫ P.incl`.
2. **The forms agree on `𝔞_M̃`.** The two routes from the torus of `L₀`
   to `G` agree, one through the Levi `M` (`L.inLevi`) and one through the
   centralizer (`L₀.inLevi`). With the compatibility of `g` and `L'.inLevi`,
   this shows that `L'.f` followed by `i'` equals `g ≫ L₀.f` followed by
   `i₀ ≫ P.incl`. Hence `β` and `β'` pulled back along
   `φ = cocharacterMapReal (g ≫ L₀.f)` and `φ' = cocharacterMapReal L'.f` take
   the same values at every `1 ⊗ ν`, and polarization makes them equal.
3. **Gluing.** `Langlands.LinearAlgebra.exists_isometric_gluing` gives a
   Euclidean space `EuclideanSpace ℝ (ULift (Fin N))` and isometric
   embeddings `emb` of `(V A₀, β)` and `emb'` of `(V A₀', β')` with
   `emb ∘ φ = emb' ∘ φ'`.
4. **Root realizations.** By `bilinForm_normalizerAction` (with `j = 𝟙 G` on
   the side of `G̃` and `j = P.incl` on the side of `D`), both embedded inner
   products are invariant under the normalizers. Then
   `exists_rootRealization` (from
   `Langlands.Endoscopy.Weighted.FormRootRealization`) builds the root
   realizations `Rr'` of `A₀'` and `Rr` of `A₀` with their root sets,
   reflections, Levi subspaces and central directions.
5. **The fields of the arrangement.**
   - `vector_eq` follows from the gluing identity.
   - `orthogonal`: for `ν` killed by the `θ`-fixed characters of `M`, the
     fifth hypothesis gives
     `Q(ν + ν') = Q(ν) + Q(ν')` for the images in `G`, where `ν'` comes
     from the torus of `L'` through `g`. Expanding `β` at the sum gives
     `β(ν, ν') = 0`, and the gluing identity turns this into orthogonality of
     the vectors `Rr.vector` and `Rr'.vector`.
   - `leviSpace'` and `leviSpace`: `RootRealization.subtorusSpace_eq_map`
     identifies the subtorus spaces with images under `emb'` and `emb`, and the
     Levi torus data give these as the flats `L'.space` and `L₀.space`.
   - `central`: a central direction of `G̃` lies in `L'.space`, so it is the
     image of some `s` in the real cocharacters of the torus of `L'`. The
     fourth hypothesis, applied with the identity of step 2, shows that `φ s`
     is a central direction of `D`, and `emb (φ s) = emb' (φ' s)`.
   - `rootSet'`, `rootSet`, `reflections'`, `reflections` and `compat` come
     directly from step 1 and step 4.
