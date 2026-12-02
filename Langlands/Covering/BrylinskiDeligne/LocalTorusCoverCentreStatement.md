# Statement: the centre of the n-fold cover of a split torus over a nonarchimedean local field

The module `Langlands.Covering.BrylinskiDeligne.LocalTorusCoverCentreStatement`
defines the proposition
`Langlands.Covering.BrylinskiDeligne.LocalTorusCoverCentreStatement`: for a
nonarchimedean local field containing a primitive `n`-th root of unity, the
left kernel of the Hilbert symbol of degree `n` is the group of `n`-th powers,
and the centre of the covering torus `LocalTorusCover.Cover hζ hT D` of a split
torus is the preimage of the image of `T_{Q,n}(F) → T(F)`. The file states this
proposition and does not prove it.

## Setting

- `F : Type u` is a field with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`, of equal or mixed characteristic; there is
  no hypothesis on the residue characteristic. `n : ℕ` is positive
  (`[NeZero n]`) and `hζ : (primitiveRoots n F).Nonempty`.
- `hilbertNormResidue hζ a b`, written `(a, b)ₙ`, is the Hilbert symbol of
  degree `n` of the units `a, b ∈ Fˣ`, an `n`-th root of unity (module
  `Langlands.KTheory.HilbertNormResidue`).
- `T` is a commutative group scheme over `Spec F` with `hT : IsSplitTorus T.toGrp`,
  `Q : QuadraticForm ℤ (cocharacterLattice T)` is a quadratic form on its
  cocharacter lattice `Y`, and `D : Bisector Q`. `polarization Q` is the
  bilinear form `B_Q(y, z) = Q(y + z) - Q(y) - Q(z)`.
- `LocalTorusCover.Cover hζ hT D` is the covering torus of the module
  `Langlands.Covering.BrylinskiDeligne.LocalTorusCover`: the central extension
  of `T(F)` by `μₙ(F)` obtained from the bisector `D` and the Hilbert symbol.
  `LocalTorusCover.groupExtension hζ hT D` is that extension; its `rightHom` is
  the projection of the cover onto `T(F)`.
- `congruenceLattice (polarization Q) n` is the lattice
  `Y_{Q,n} = {y ∈ Y : n ∣ B_Q(y, z) for all z ∈ Y}` (module
  `Langlands.Covering.BrylinskiDeligne.CongruenceLattice`).
- `R : CocharacterSublatticeRealization (congruenceLattice (polarization Q) n) m`
  is a split torus `R.torus` whose cocharacter lattice is identified with
  `Y_{Q,n}`, with a homomorphism `R.hom : R.torus → T` inducing the inclusion
  `Y_{Q,n} ⊆ Y` (module `Langlands.GroupScheme.Torus.CocharacterSublattice`).
  The image of `T_{Q,n}(F) → T(F)` is
  `(rationalPoints.map (CommGroupScheme.groupHom R.hom)).range`.
- `TorusSymbol.cocharacterPoint y a` is the evaluated cocharacter `y(a) ∈ T(F)`
  for `y ∈ Y` and `a ∈ Fˣ`.

## The statement

The proposition has one universe parameter `u`, the universe of `F`. For every
such `F`, `n` and `hζ`, it is the conjunction of:

1. For every `a : Fˣ`: `(a, b)ₙ = 1` for every `b : Fˣ` if and only if
   `c ^ n = a` for some `c : Fˣ`.
2. For every split torus `T` over `F`, quadratic form `Q` on its cocharacter
   lattice and bisector `D` of `Q`, and every realization `R` of `Y_{Q,n}` (for
   any `m`):

   ```
   Subgroup.center (LocalTorusCover.Cover hζ hT D) =
     (rationalPoints.map (CommGroupScheme.groupHom R.hom)).range.comap
       (LocalTorusCover.groupExtension hζ hT D).rightHom
   ```

   and

   ```
   (Subgroup.center (LocalTorusCover.Cover hζ hT D)).map
       (LocalTorusCover.groupExtension hζ hT D).rightHom =
     (rationalPoints.map (CommGroupScheme.groupHom R.hom)).range
   ```

   that is, the centre is the preimage of the image of `T_{Q,n}(F)` in `T(F)`,
   and the image of the centre in `T(F)` is that image.
3. For the same `T`, `Q` and `D`: every element `e` of the cover whose
   projection is `TorusSymbol.cocharacterPoint y a`, with
   `y ∈ congruenceLattice (polarization Q) n` and `a : Fˣ`, lies in the centre.

Clauses 2 and 3 are stated together, after the quantifiers over `T`, `Q` and
`D`: the proposition has the shape `clause 1 ∧ ∀ T Q D, clause 2 ∧ clause 3`.

## Correspondence with the sources

- Clause 1 is the nondegeneracy of the Hilbert symbol read on the left: the
  class of `a` in `Fˣ/Fˣⁿ` pairs trivially with every class only if it is
  trivial. Weissman uses this nondegeneracy in the proof of Proposition 4.1
  (printed p. 178); in the Library it is part of the proposition
  `HilbertNormResidueLocalLawsStatement` of the module
  `Langlands.KTheory.HilbertNormResidueLocalLawsStatement`.
- Clause 2. Weissman, Proposition 4.1 (printed p. 178): for a split torus over
  a local field, the image `Z†(T)` in `T(F)` of the centre of the cover (the
  exact sequence `1 → μₙ → Z(T̃) → Z†(T) → 1` of Proposition 3.2, printed
  p. 177) is the image `ι(T#(F))` of the isogeny `ι : T# → T` given by the
  inclusion of `Y# = {y : B(y, Y) ⊆ nℤ}` in `Y`. `Y#` is `Y_{Q,n}`, `T#` is
  `R.torus` and `ι` is `R.hom`; the second equation of clause 2 is this
  proposition. The first equation says that the centre is the full preimage
  of `Z†(T)`, which holds because the kernel `μₙ(F)` of the projection is
  central. Weissman's proof uses the commutator formula
  `C(y₁(u₁), y₂(u₂)) = (u₁, u₂)ₙ^{B(y₁, y₂)}` (printed p. 178), which is the
  second relation of Gan–Gao §3.3 (printed p. 205).
- Clause 3 and clause 2 together give Gan–Gao §3.4 (printed p. 206): the centre
  `Z(T̃)` is generated by `μₙ(F)` and the elements `y(a)` with
  `y ∈ Y_{Q,n} = Y ∩ nY*` and `a ∈ Fˣ`. Gan–Gao take `T_{Q,n}` to be the split
  torus with cocharacter group `Y_{Q,n}` and `h : T_{Q,n} → T` the isogeny
  given by the inclusion `Y_{Q,n} ⊆ Y`; a realization `R` is such a torus with
  such an isogeny.

## Scope

The statement concerns the centre only. It says nothing about maximal abelian
subgroups of the cover, about the pull-back of the cover to `T_{Q,n}(F)`
(Gan–Gao's covering torus `T̃_{Q,n}` and the exact sequence
`Ker(h) → T̃_{Q,n} → Z(T̃)`), about archimedean fields, or about topologies on
the cover and its centre.

## Sources

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, in *L-groups and the Langlands program for covering groups*,
Astérisque 398 (2018), §3.3 (printed p. 205, PDF p. 223) and §3.4 (printed
p. 206, PDF p. 224 of the retained file). Literature ID
`gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.

M. H. Weissman, *Metaplectic tori over local fields*, Pacific J. Math. 241
(2009), no. 1, 169–200, Proposition 3.2 (printed p. 177, PDF p. 11) and
Section 4 with Proposition 4.1 (printed p. 178, PDF p. 12). Literature ID
`weissman-2009-metaplectic-tori-local-fields`, SHA-256
`37727a6bf1a445086c893ae34a7d43de5fbfca498057dc2add9a8b5e8e145a38`.
