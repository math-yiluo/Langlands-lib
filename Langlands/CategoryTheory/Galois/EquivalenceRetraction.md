# Retractions of automorphism groups of fibre functors from an equivalence on a subcategory

The module `Langlands.CategoryTheory.Galois.EquivalenceRetraction` builds the retraction of a
map of fundamental groups that comes from an equivalence of a full subcategory with the whole
category. It is the abstract form of the argument of Katz (1986), Corollaries (1.4.7) and
(1.4.10), pp. 81–83, where `D` is the category of finite étale covers of `𝔾_m`, `C` that of the
punctured end, `Φ` pullback and `P` the special covers. All results apply to the indicated
functors on arbitrary categories `C` and `D`: no Galois category or fibre functor structure is
assumed. Continuity refers to the topologies that `Mathlib.CategoryTheory.Galois.Topology` defines
on `Aut F` and `Aut F'` for any functors to `FintypeCat`, induced from the products of the
discrete groups `Aut (F.obj X)` and `Aut (F'.obj Y)`.

## Setting

Categories `C` and `D`, functors `F : D ⥤ FintypeCat` and `F' : C ⥤ FintypeCat`, a functor
`Φ : D ⥤ C` and an isomorphism `c : Φ ⋙ F' ≅ F`.

- `autTransport F F' Φ c : Aut F' →* Aut F` whiskers an automorphism of `F'` with `Φ` and
  conjugates it by `c` (Mathlib's `Functor.mapAut` and `Aut.autMulEquivOfIso`). Its component at
  `X` is `c.inv.app X ≫ σ.app (Φ X) ≫ c.hom.app X` (`autTransport_hom_app`, by `rfl`).
- `autTransport_smul`: the action of `autTransport … σ` on `F X` is the action of `σ` on
  `F' (Φ X)` conjugated by `c`; `autTransport_smul_eq_self_iff`: it acts trivially on `F X`
  exactly when `σ` acts trivially on `F' (Φ X)`, since `c.app X` is a bijection.

## The retraction

Let `P : ObjectProperty D` be such that `P.ι ⋙ Φ` is an equivalence from the full subcategory of
`P` onto `C` (instance argument `[(P.ι ⋙ Φ).IsEquivalence]`).

- `whiskeringLeftFullyFaithful`: whiskering with `P.ι ⋙ Φ` is fully faithful on functors to
  `FintypeCat` (Mathlib's `Equivalence.congrLeft`).
- `subcategoryFiberIso : P.ι ⋙ F ≅ (P.ι ⋙ Φ) ⋙ F'`, from `c`.
- `autRetraction F F' Φ c P : Aut F →* Aut F'` restricts an automorphism of `F` to the full
  subcategory, transports it along `subcategoryFiberIso` and takes the unique automorphism of
  `F'` whose whiskering it is (`FullyFaithful.autMulEquivOfFullyFaithful`).

## Results

- `autRetraction_eq_iff_hom_app`: `autRetraction … g = σ` exactly when
  `c.hom.app X ≫ g.app X ≫ c.inv.app X = σ.app (Φ X)` for every `X` with `P`. Both directions
  compare components on the full subcategory (`Aut.ext`, `Iso.ext`, `NatTrans.ext`).
- `autRetraction_eq_iff`: equivalently, `g` and `autTransport … σ` have the same component at
  every `X` with `P`.
- `autRetraction_autTransport`: `autRetraction` is a retraction of `autTransport`.
- `autRetraction_eq_one_iff`: its kernel is the set of `g` acting as the identity on `F X` for
  every `X` with `P`.
- `autRetraction_eq_of_hom_app_eq`: automorphisms with the same components on the objects with
  `P` have the same image.
- `continuous_autRetraction`: `autRetraction` is continuous for the product-induced topologies on
  `Aut F` and `Aut F'` (Mathlib's `autEmbedding_isClosedEmbedding` identifies the topology of
  `Aut F'` with the one induced from the product of the discrete groups `Aut (F'.obj Y)`); the
  only hypothesis is the equivalence `[(P.ι ⋙ Φ).IsEquivalence]`. At an
  object `Y` of `C` the proof picks the preimage `X` of `Y` under the equivalence and an
  isomorphism `i : Φ X ≅ Y`; by naturality the component of `autRetraction … g` at `Y` is the
  conjugate by `F'.map i` and `c.app X` of the component of `g` at `X`, a continuous function of
  `g` into a discrete group.
