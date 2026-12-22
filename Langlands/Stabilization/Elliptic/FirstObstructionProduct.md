# Points of a reductive group as products of torus and derived-group points

Supporting lemmas for `Langlands.Stabilization.Elliptic.FirstObstructionStatement`
(Kottwitz 1986, §6.2): after base change to a splitting field of a maximal torus `T` of a
connected reductive group `M`, every point of `M` is a product `t · y` of a point `t` of `T` and a
point `y` of the derived group. This is the step in Kottwitz's argument that lets a
`G(F̄ ⊗ 𝔸)`-conjugator be replaced by one in the derived group.

- `IsSplitTorus.exists_section_of_surjective_cocharacter`: a homomorphism `f : A ⟶ C` of
  commutative group schemes over a field, with `C` a split torus, which is surjective on
  cocharacter lattices has a section. The cocharacter lattice of `C` is free, so the surjection
  of lattices splits (`Module.projective_lifting_property`); the splitting is realised by a
  homomorphism `C ⟶ A` (`IsSplitTorus.exists_hom_of_cocharacterMap`), and homomorphisms out of a
  split torus are determined by their effect on cocharacters.
- `GroupScheme.exists_torus_mul_derived`: let `M` be connected reductive over `k` with derived
  subgroup `d : D ⟶ M` and maximal torus `i : T ⟶ M`, and let `T` split over the extension
  `L`. For every test scheme `Z` over `Spec L` (given by `a : Z ⟶ Spec L` over `k`) and every
  `Z`-point `x` of `M`, there are `Z`-points `t` of `T` and `y` of `D` with
  `i(t) · d(y) = x`. Proof: the cocentre quotient `q : M ⟶ D'` of
  `cocenterQuotientExistence` is a torus quotient with kernel the image of `d`, and `i ≫ q` is
  surjective on cocharacters over `L`, where `D'` splits. A section `s` of `i ≫ q` over `L`
  gives `t := s(q(x))` with `q(i(t)) = q(x)`, so `i(t)⁻¹ · x` lies in the kernel of `q`, the
  image of `d`.
- `RegularDatum.isSplitTorus_torus`: the maximal torus of `G₀` splits over `F̄`.
- `RegularDatum.exists_torus_mul_derived`: the previous statement for `G₀`, its maximal torus
  and its derived group, on every test scheme over `F̄`.
