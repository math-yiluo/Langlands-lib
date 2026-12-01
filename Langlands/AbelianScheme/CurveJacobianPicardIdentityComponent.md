# The Jacobian of a curve is the identity component of its Picard scheme

Module `Langlands.AbelianScheme.CurveJacobianPicardIdentityComponent`,
namespace `Langlands.AbelianScheme`.

## Declarations

Throughout, `k` is a field and `c : C ⟶ Spec k` is a morphism of schemes with
`SmoothOfRelativeDimension 1 c` and `IsProper c`. Geometric connectedness of
`c` is not assumed.

- `nonempty_iso_of_representableBy_picardFunctorDegree_zero c J r hr P hP`.
  Let `J` be an abelian scheme over `Spec k`, and let
  `r : (picardFunctorDegree c 0).obj.RepresentableBy J.X` be a
  representation of the degree-zero Picard functor `Pic⁰_{C/k}` of the
  `weil-conjectures` package (the fppf sheafification of the functor of line
  bundles on `C ×_k T` of degree zero on every fibre) such that
  `IsPicardZeroMul c r` (the tensor product of line bundles goes to the group
  law of `J`). Let `P` be a commutative group scheme over `Spec k` with
  `IsPicardIdentityComponent c P` (module
  `Langlands.AbelianScheme.PicardIdentityComponent`: `P` is the identity
  component of the Picard scheme `Q` of `c`, with the group law given by the
  tensor product). Then `Nonempty (J.toCommGroupScheme ≅ P)`.
- `IsCurveJacobianPair.nonempty_iso_of_isPicardIdentityComponent c hJ hP`.
  If `IsCurveJacobianPair c J F` (module
  `Langlands.AbelianScheme.CurveJacobianPair`) and
  `IsPicardIdentityComponent c P`, then `Nonempty (J.toCommGroupScheme ≅ P)`.
  A Jacobian pair consists of a representation `r` as above with
  `IsPicardZeroMul c r` and the morphism `F`; the theorem applies the first
  one to `r` and does not use `F`.

Both theorems depend on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.

## Proof

Unpack `hP` into the Picard scheme `Q`, the representation
`e : (picardFunctor c).obj.RepresentableBy Q.X` with `IsPicardMul c e`, and
the homomorphism `i : P ⟶ Q` with
`IsRelativeIdentityComponent Q.toGrp (CommGroupScheme.groupHom i)`. In
particular `i` is an open immersion, hence a monomorphism. Smoothness of `c`
gives the flatness and local finite presentation needed by the degree lemmas
of the `weil-conjectures` package.

1. **The inclusion `J → Q`.** The inclusion of sheaves
   `picardFunctorDegreeι c 0 : Pic⁰_{C/k} ⟶ Pic_{C/k}` applied to the
   universal element of `r` gives an element of `Pic_{C/k}(J)`, hence, via
   `e`, a morphism `j : J.X ⟶ Q.X`. By naturality of `e`, `r` and the
   inclusion, for every `a : T ⟶ J.X` the element of `Pic_{C/k}(T)`
   classified by `a ≫ j` is the image under the inclusion of the element of
   `Pic⁰_{C/k}(T)` classified by `a`.
2. **`j` is a monomorphism and a homomorphism.** Since the inclusion is
   injective on sections (`injective_picardFunctorDegreeι_app`) and `e`, `r`
   are bijections, `a ≫ j = b ≫ j` implies `a = b`. The package lemma
   `isMonHom_of_isPicardMul` shows `IsMonHom j`: its hypotheses are
   `IsPicardMul c e`, `IsPicardZeroMul c r`, closure of the degree-zero
   subfunctor under products (`mul_mem_picardSubfunctorDegree`), and the
   compatibility of `j` with the classes of line bundles of degree zero, which
   is step 1 together with `picardFunctorDegreeι_app_toSheafify`.
3. **`j` factors through `P`.** The abelian scheme `J` is geometrically
   connected over `k` and `j` sends the unit section to the unit section, so
   `RelativeIdentityComponent.inRelativeIdentityComponent_of_geometricallyConnected`
   and `inRelativeIdentityComponent_iff_range_subset` show that the image of
   `j` lies in the underlying set of the relative identity component, which is
   the image of `i` (`IsRelativeIdentityComponent.range_eq_underlyingSet`).
   As `i` is an open immersion, `IdentityComponent.liftHom` gives a group
   homomorphism `y : J ⟶ P` with `y ≫ i = j`.
4. **The degree on `Q`.** Let `δ : Q → ℤ` be the degree
   (`picardDegree c`) of the universal element of `Pic_{C/k}(Q)`. By
   `picardDegree_map`, the degree of the element classified by any
   `a : T ⟶ Q.X` at `t` is `δ (a t)`. Points in the image of `j` have degree
   zero by step 1 and `picardDegree_picardFunctorDegreeι`.
5. **The degree vanishes on the identity component.** A point of the image
   of `i` is the image under `Q.X.hom.fiberι s` of a point `z` of the fibre of
   `Q` over the point `s` of `Spec k` lying in the connected component of the
   identity point of that fibre. The degree of a section of `Pic_{C/k}` is
   locally constant (`isLocallyConstant_picardDegree`), so `δ ∘ fiberι` is
   constant on this connected component and `δ` at the point equals `δ` at
   the image of the identity point of the fibre. The base change of `j` to the
   fibre is a homomorphism, so it sends the identity point of the fibre of `J`
   to the identity point of the fibre of `Q`; by
   `RelativeIdentityComponent.residueFiberPoint_fiberι` the image of the
   latter in `Q` is the image under `j` of a point of `J`, where `δ` is zero
   by step 4.
6. **`P` maps to `J`.** By steps 4 and 5 the element of `Pic_{C/k}(P)`
   classified by `i` has degree zero at every point of `P`, so by
   `exists_picardFunctorDegreeι_app_eq` it comes from an element of
   `Pic⁰_{C/k}(P)`, classified via `r` by a morphism `z : P.X ⟶ J.X`; step 1
   gives `z ≫ j = i`.
7. **`y` is an isomorphism.** `y ≫ z ≫ j = y ≫ i = j`, so `y ≫ z = 𝟙` by
   step 2; `z ≫ y ≫ i = z ≫ j = i`, so `z ≫ y = 𝟙` because `i` is a
   monomorphism. Hence `y` is an isomorphism of group objects with inverse
   `z` (`Grp.mkIso`), which is the required isomorphism of commutative group
   schemes.

## Provenance

J. S. Milne, *Jacobian varieties*, registered as
`milne-jacobian-varieties-1986-author-2021`: §1 (PDF p. 2) notes that for a
connected `k`-scheme `T` and an invertible sheaf `ℒ` on `C × T` the degree
of `ℒ_t` does not depend on `t`, and defines `P⁰_C(T)` as the group of
invertible sheaves on `C × T` whose fibres have degree zero, modulo
`q^* Pic(T)`. Theorem 1.1 (PDF p. 2) gives an abelian variety `J` and a
morphism of functors `ι : P⁰_C → J` such that `P⁰_C(T) → J(T)` is an
isomorphism whenever `C(T)` is nonempty. It need not be an isomorphism in
general (the opening of §1 notes that `J(k)` and `Pic⁰(C)` can differ), so
`J` does not represent `P⁰_C` itself. It represents the fppf sheafification
of `P⁰_C`: for a finite Galois extension `k'/k` with `C(k')` nonempty
(PDF p. 2), every `k`-scheme `T` has the fppf covering `T_{k'} ⟶ T`, and
`ι` is an isomorphism on every `T'` over `T_{k'}`, because `C(T')` is
nonempty. The functor `picardFunctorDegree c 0` used here sheafifies the
functor of degree-zero line bundles without dividing by `q^* Pic(T)`. Its
sheafification is the same, because line bundles pulled back from `T` are
trivial locally on `T`. The page of `Langlands.AbelianScheme.CurveJacobianPair`
(section "Relation to the source") gives this comparison; as it explains,
an abelian scheme `J` with a representation `r` as above is a Jacobian of
`C` in the sense of Theorem 1.1.
Bosch, Lütkebohmert and Raynaud, *Néron Models*, registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §8.4 (printed p. 233, PDF
p. 240) denotes by `Pic⁰_{X/k}` the identity component of the Picard scheme
over a field. The two theorems identify these objects: the scheme
representing the sheafified degree-zero Picard functor is the identity
component of the Picard scheme. The argument above (geometric connectedness of `J` for one
inclusion, local constancy of the degree for the other) is derived from these
definitions; it does not follow a particular proof in either source.
