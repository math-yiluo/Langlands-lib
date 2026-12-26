# The normalized local Langlands correspondence for tori: statements

This module states the local Langlands correspondence for algebraic tori over the
characteristic-zero local fields, for the three Weil projections of
`Langlands.Endoscopy.MW.Triplet`, together with the reciprocity it is normalized by. The
vocabulary is that of `Langlands.Endoscopy.TorusLLC.Basic` and
`Langlands.Endoscopy.TorusLLC.Reciprocity`. All statements are `Prop`-valued definitions
in `Langlands.Endoscopy.TorusLLC`; this module proves none of them.

## Reciprocity

- `NonarchReciprocityStatement`: for every field `F : Type` with a valuative relation, a
  topology, `IsNonarchimedeanLocalField F` and characteristic zero, there is exactly one
  reciprocity datum `r` for `nonarchProjection F` with `IsGeometricReciprocity F r`, and
  every such datum satisfies `IsWeilReciprocity`: each `r_E` is continuous, surjective,
  with kernel the closure of the commutator subgroup of `W_E`. This is local class field
  theory for the actual local Weil group and all its finite subextensions, in Tate's
  normalization (1.1), (W1) and (1.4.1).
- `ArchimedeanReciprocityStatement`: `realReciprocity` and `complexReciprocity` satisfy
  `IsWeilReciprocity` (Tate (1.4.3)).

## The correspondence

- `NonarchTorusLLCStatement`: for every such `F` and every geometric reciprocity datum
  `r`, there is exactly one `L : Correspondence (nonarchProjection F)` with
  `IsNormalizedTorusLLC (nonarchProjection F) r L`.
- `RealTorusLLCStatement`: there is exactly one correspondence for
  `MW.realWeilProjection` normalized by `realReciprocity`.
- `ComplexTorusLLCStatement`: there is exactly one correspondence for
  `complexProjection` normalized by `complexReciprocity`.
- `TorusLLCStatement` is the conjunction of the five statements above.

Spelled out, `IsNormalizedTorusLLC q r L` says that for every torus `T/F` the map
`L_T : Z¹_cts(W, T̂) → Hom_cts(T(F), ℂˣ)` is a homomorphism that is surjective, whose
fibres are exactly the classes modulo coboundaries, and that sends a cocycle to a
unitary character exactly when its image in `T̂` is bounded; that `L` is natural for
every morphism of tori; and that for every finite subextension `E` and `w ∈ W_E` the
character `L(z)` of `Res_{E/F} 𝔾ₘ (F) = Eˣ` takes the value `z(w)` at the identity
embedding on `r_E(w)`. No correspondence, induced-torus formula or consequence of them is
an assumption of any statement: the reciprocity datum in `NonarchTorusLLCStatement` is
quantified over the data of `IsGeometricReciprocity`, whose existence and uniqueness are
`NonarchReciprocityStatement`.

## The opposite convention

`OppositeConventionStatement` (universe-polymorphic in the field and the group) has two
parts. For every nonarchimedean local field, `r` satisfies `IsArithmeticReciprocity`
exactly when `Reciprocity.inv r` satisfies `IsGeometricReciprocity`. For every
characteristic-zero field with a topology, every `q`, every reciprocity datum `r` and
every correspondence `L`, `L` is normalized by `r` exactly when `Correspondence.inv L` is
normalized by `Reciprocity.inv r`. With `NonarchTorusLLCStatement` it gives the unique
correspondence for arithmetic reciprocity, `L ↦ L⁻¹` of the geometric one, and likewise
for the archimedean data `Reciprocity.inv realReciprocity` and
`Reciprocity.inv complexReciprocity`. Both parts are elementary: the arithmetic Artin
symbol is the geometric symbol of the inverse unit, and inversion preserves surjectivity,
the fibres, unitarity, naturality and the normalization formula.

## Sources

- A. Borel, *Automorphic L-functions*, Corvallis Part II (1979), §9.1–9.4, printed
  pp. 41–42 (PDF pp. 50–51), source `borel-1979-automorphic-l-functions`: for a torus `T`
  over a local field `k`, Langlands' canonical bijection between `H¹(W_k, T̂)` and the
  continuous characters of `T(k)` (Langlands, *Representations of abelian algebraic
  groups*, Theorem 1), with the complex and real cases in §9.3–9.4.
- T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
  Appendix B, pp. 73–74, source `kaletha-covers-2209-14357-v2`: the correspondence is
  functorial in the torus, and Lemma B.1 identifies unitary characters with the classes
  all of whose cocycles are bounded.
- J. Tate, *Number theoretic background*, Corvallis Part II (1979), §1.1 and §1.4,
  printed pp. 3 and 6 (PDF pp. 12 and 15), source `tate-1979-number-theoretic-background`:
  the reciprocity isomorphisms `C_E ≅ W_E^{ab}` and their normalization.

The statements use the sources as follows. The correspondence is stated on cocycles, a
homomorphism from the group of continuous cocycles whose fibres are the cohomology
classes, rather than as an isomorphism on `H¹`. Uniqueness is asserted for the whole
family of tori, which is the content of naturality together with the induced-torus
normalization. The Weil groups and their projections are exactly those of `MW.Triplet`:
`Weil.Local.SepClosed.localProjection F F̄` on `F̄ = AlgebraicClosure F`, the real Weil
group through `realClosureEquiv`, and `ℂˣ` with the trivial projection.
