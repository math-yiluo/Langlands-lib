# Sections of étale schemes over a strictly Henselian local ring and geometric points

Let `R` be a local ring, `k̄` the algebraic closure of its residue field, and
`AbelianScheme.geometricSpecialPoint R : Spec k̄ ⟶ Spec R` the geometric special point.
The module `Langlands.AlgebraicGeometry.StrictHenselianEtaleSections` shows the following
for an étale `p : X ⟶ Spec R`. Sections of `p` are determined by their value at the
geometric special point. If `R` is Henselian with separably closed residue field, then
every geometric point of `X` over the geometric special point is such a value.

## Contents

- `eq_of_comp_eq_of_residueFieldMap_surjective` (rigidity of field-valued points). Let
  `g₁ g₂ : Spec K ⟶ X` take the same value at a point `t`, have equal composites with
  `f : X ⟶ Y`, and suppose the residue field map of `f` at `g₂ t` is surjective. Then
  `g₁ = g₂`. Proof: write each `gᵢ` as a pair (point, residue field embedding) with
  `Scheme.SpecToEquivOfField`. The points agree, and the embeddings agree after composing
  with the surjective residue field map.
- `geometricSpecialPoint_apply`: the geometric special point maps every point to
  `closedPoint R`.
- `residueFieldMap_surjective_of_etale`: if the residue field of `R` is separably closed
  and `p` is étale, then the residue field map of `p` at any point over the closed point is
  surjective. The extension is separable (étale implies formally unramified), and its base
  is separably closed.
- `eq_of_geometricSpecialPoint_comp_eq` assumes `p` formally unramified and locally of
  finite type. Two sections `σ τ` of `p` that agree after precomposition with the geometric
  special point are equal. The diagonal of `p` is an open immersion
  (`FormallyUnramified.isOpenImmersion_diagonal`). The preimage of its range under
  `(σ, τ) : Spec R ⟶ X ×_R X` is open and contains the closed point, hence is everything
  (`Scheme.preimage_eq_top_of_closedPoint_mem`). So `(σ, τ)` factors through the diagonal.
  No separatedness is needed.
- `exists_section_of_geometricSpecialPoint` assumes `R` Henselian with separably closed
  residue field and `p` étale. Every `y : Spec k̄ ⟶ X` with `y ≫ p` equal to the geometric
  special point equals `geometricSpecialPoint R ≫ σ` for a section `σ` of `p`. Let `z` be
  the image point of `y`. The residue field map at `z` is bijective, so `z` gives a point
  `b` of `X` over the residue field of the closed point.
  `CommutativeAlgebra.HenselianSections.exists_section_of_smooth` extends `b` to a section
  `σ`. Rigidity, applied with the bijective residue field map at `z`, gives
  `geometricSpecialPoint R ≫ σ = y`.

## Provenance

These are standard facts on étale schemes over strictly Henselian local rings (Hensel's
lemma in the form of lifting sections of étale morphisms). The proofs here are internal and
use the Henselian section result `Langlands.CommutativeAlgebra.HenselianSections`.

The module `Langlands.AbelianScheme.NeronModelSpecialPoints` uses these lemmas as a direct
method for specializing points of the étale `ℓ^ν`-torsion of the Néron model to its
geometric special fibre. SGA 7 I, Exposé IX makes the corresponding comparison through the
finite part instead. By (2.2.3.1), a quasi-finite separated scheme over a Henselian trait
is the sum of a finite part and a part with empty special fibre. For the `ℓ^ν`-torsion of the
open subgroup `A^o` of the Néron model with connected fibres, (2.2.3.3) identifies the
special fibre of its finite part with the `ℓ^ν`-torsion of `A_o^o`.
2.2.4 uses that finite étale schemes over a Henselian trait are equivalent to finite étale
schemes over its residue field. Source: transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, (2.2.3.1)–2.2.4.
