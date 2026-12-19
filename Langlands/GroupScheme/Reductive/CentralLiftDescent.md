# Fppf descent of lifts through central kernels

Module `Langlands.GroupScheme.Reductive.CentralLiftDescent`.

## Mathematical content

Let `S` be a scheme and let `πC : C ⟶ G`, `πD : D ⟶ H` and `e : G ⟶ H` be
homomorphisms of group schemes over `S`. Say that `e` **lifts** through `πC` and `πD`
(`HasLift πC πD e`) when some homomorphism `ψ : C ⟶ D` satisfies `ψ ≫ πD = πC ≫ e`.

The module proves that, when every point of `C` is fppf-locally a product of
commutators and `πD` has central kernel, the existence of a lift is an fppf-local
property on `S`, and that lifts exist after twisting by inner automorphisms when `πD` is
a central isogeny. These are the local-to-global steps in the uniqueness and functoriality
of simply connected central covers of semisimple groups (B. Conrad, *Reductive group
schemes*, 2014, Exercise 6.5.2): a lift through a central cover is unique when it exists,
because two lifts differ by a homomorphism into the central kernel, which kills
commutators; hence local lifts glue.

Main results:

- `localValue_eq` (**pointwise rigidity**). Let `a₁` and `a₂` be lifts of `e` defined
  after base change to `S`-schemes `U₁` and `U₂`. Then at every point `x` of `C` with
  values in an `S`-scheme `Z` mapping to both `U₁` and `U₂`, the values of `a₁` and `a₂`
  agree. Here `localValue a u x` is the value of a homomorphism `a` defined over `U` at a
  point `x` over `Z`, transported along `u : Z ⟶ U`.
- `hasLift_of_cover` (**fppf descent of lifts**). If every point of `C` is fppf-locally a
  product of commutators, `πD` has central kernel, and `e` lifts after base change to
  each member of an fppf covering family of `S`, then `e` lifts over `S`.
- `hasLift_of_fppf`: the same along a single flat, surjective morphism locally of finite
  presentation (via `singleCover`, the covering family with one member).
- `HasLift.comp`: lifts compose: if `e` lifts through `πC, πD` and `e'` lifts through
  `πD, πE`, then `e ≫ e'` lifts through `πC, πE`.
- `locallyCommutator_baseChange`: the commutator hypothesis on `C` persists under base
  change of `S`.
- `hasLift_of_conj` (**lifting through an inner twist**). Suppose every point of `C` is
  fppf-locally a product of commutators, `πD` is a central isogeny, `d : C ⟶ D` is a
  homomorphism and `t` is a point of `H` over `S` with
  `πC ≫ φ = d ≫ πD ≫ inn(t)`, where `inn(t)` is conjugation by `t`. Then `φ` lifts
  through `πC` and `πD`.
- `hasLift_of_cover_conj` (**lifting through local conjugations**). Suppose every point of
  `C` is fppf-locally a product of commutators, `πD` is a central isogeny and `d : C ⟶ D` is
  a homomorphism. Suppose that on each member `U_k` of an fppf covering family of `S` there
  is a point `t_k` of `H` over `U_k` with `x ≫ (πC ≫ φ) = t_k · (x ≫ (d ≫ πD)) · t_k⁻¹` for
  every point `x` of `C` over every `S`-scheme mapping to `U_k`. Then `φ` lifts through `πC`
  and `πD`. This is the form of the conclusion of the Library theorem
  `reductiveIsogenyTorusRigidity`.

Auxiliary declarations: `localValue_apply` (the defining formula), `localValue_naturality`
(compatibility with restriction of points), `coverPointsEquiv_symm_left` (the underlying
morphism of a pulled-back point), `localValue_baseChange_map` (values of a base-changed
homomorphism `q` are the values `x ≫ q` on the original group), `localValue_comp_hom`
(values of a composite), `baseChange_hom_ext` (a homomorphism defined after base change to
`U` is determined by its values) and `localValue_innerIso` (values of conjugation by a base
point coming from a point `s` of the original group are `y ↦ s y s⁻¹`).

## Proof

*Pointwise rigidity.* Fix `x` over `Z`. By hypothesis there is an fppf covering family of
`Z` on whose members `x` is a product of commutators; points are determined by their
restrictions to such a family (`RelativeDerived.fppfCover_hom_ext`), so it suffices to
treat one member `V`. On points over `V`, the two maps `F = localValue a₁` and
`F' = localValue a₂` are group homomorphisms with `F y ≫ πD = F' y ≫ πD` for every `y`
(`localValue_comp`), so `F y * (F' y)⁻¹` lies in the kernel of `πD`, which is central.
Two homomorphisms whose quotient is central agree on commutators
(`SL2CentralExtension.eq_on_commutator_of_centralDifference`), hence on `x`.

*Descent.* Choose lifts `a_i` over the members `U_i` of the cover. Pointwise rigidity
applied to the points of `C ×_S U_i` and `C ×_S U_j` with equal image in `C` shows that the
`a_i` are compatible in the sense of `Descent.FppfCoverHomDescent.Compatible`, so they
descend to `ψ : C ⟶ D` with base changes `a_i`. The equation `ψ ≫ πD = πC ≫ e` holds after
base change to every member, hence over `S` (`Descent.FppfCoverHomDescent.groupHom_ext`).

*Inner twist.* Let `p : V = S ×_H D ⟶ S` be the base change of `πD` along `t`; it is flat,
surjective and locally of finite presentation because the isogeny `πD` is. The second
projection gives a point `s` of `D` over `V` with `πD(s) = t` after base change to `V`.
Conjugation is natural for homomorphisms (`innerIso_hom_comp`) and base change
(`baseChange_innerIso_hom`), so the base change of `d` followed by `inn(s)` is a lift of
`φ` over `V`,
and `hasLift_of_fppf` descends it.

*Local conjugations.* For each `k`, let `V_k = U_k ×_H D` be the base change of `πD` along
`t_k`; it is flat, surjective and locally of finite presentation over `U_k`, so the `V_k`
form an fppf covering family of `S`. The second projection gives a point `s_k` of `D` over
`V_k` with `πD(s_k) = t_k`. Over `V_k`, the base change of `d` followed by conjugation by
`s_k` is a lift of `φ`: by `baseChange_hom_ext` this is checked on values, where it is the
hypothesis on `t_k` (with `localValue_comp_hom`, `localValue_baseChange_map` and
`localValue_innerIso`). `hasLift_of_cover` then descends these local lifts.
