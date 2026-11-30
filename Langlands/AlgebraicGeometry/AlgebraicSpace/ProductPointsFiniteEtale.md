# Finite étale algebras in the proof of Proposition 5.2

Helper module (pure algebra) for the finite étale cover in Conrad's proof of Proposition 5.2
(Brian Conrad, *Weil and Grothendieck approaches to adelic points*, December 31, 2011, printed
pp.13–14). It contains no statement from the literature. Conrad writes each unramified
extension as `O_v[t]/(f_v)` for a monic `f_v` with irreducible reduction, and says that the
product of these extensions is a finite étale cover of the product of the rings `O_v`. This
module proves the two algebraic facts behind that sentence, for arbitrary local rings and
arbitrary index sets: for a monic `m ∈ O[X]` over a local ring `O` whose reduction is
irreducible and separable, `O[X]/(m)` is étale over `O`; and a product of étale algebras that
are free of one finite rank is étale over the product of the base rings.

Étale means Mathlib's `Algebra.Etale`: formally étale and of finite presentation.

## Declarations

Namespace `Langlands.AlgebraicGeometry.AlgebraicSpace.ProductPointsFiniteEtale`.

- `etale_adjoinRoot`: for a commutative ring `R` and a monic separable `f ∈ R[X]`, the algebra
  `R[X]/(f)` (`AdjoinRoot f`) is étale over `R`. Separability gives `a f + b f' = 1`, so
  `(f, 1)` is a standard étale pair (Mathlib's `StandardEtalePair`, with the certificate
  `f' · b + f · a = 1^0`). Its ring `R[X][Y]/(f, Y · 1 - 1)` is étale over `R` by Mathlib. The
  maps `X ↦ root` (`StandardEtalePair.lift`) and `root ↦ X` (`AdjoinRoot.liftAlgHom`) are
  inverse `R`-algebra maps (`StandardEtalePair.hom_ext`, `AdjoinRoot.algHom_ext`), and
  étaleness transfers along the isomorphism (`Algebra.Etale.of_equiv`).
- `separable_of_reduction`: let `O` be a local ring with residue field `κ` and `m ∈ O[X]`
  monic. If the reduction `m̄ ∈ κ[X]` (`UnramifiedHensel.reduction m`) is irreducible and
  separable, then `m` is separable. The ring `O[X]/(m)` is local with maximal ideal
  `𝔪 · O[X]/(m)` (`UnramifiedHensel.isLocalRing`, `UnramifiedHensel.isMaximal_map`). The
  reduction map `O[X]/(m) → κ[X]/(m̄)` kills this ideal and sends the class of `m'` to the
  class of `m̄'`. That class is nonzero: otherwise `m̄` divides `m̄'`, and since `m̄` is
  separable it would be a unit, contradicting irreducibility. So the class of `m'` is a unit
  of `O[X]/(m)`, which gives `g m' - q m = 1` in `O[X]`.
- `lmul'_comparison`: for ring maps `A i → B i`, the multiplication map of
  `(∏ B i) ⊗[∏ A i] (∏ B i)` is, in the factor `i`, the multiplication map of
  `B i ⊗[A i] B i` applied to the image under `ProductPointsDescent.comparison`.
- `formallyUnramified_pi`: if every `B i` is formally unramified over `A i` and free with a
  basis indexed by the same `Fin d`, then `∏ B i` is formally unramified over `∏ A i`. An
  algebra `S` essentially of finite type over `R`, in particular a finite one, is formally
  unramified if and only if there is `t ∈ S ⊗[R] S` with `(1 ⊗ s - s ⊗ 1) t = 0` for all `s`
  and with product `1` (Mathlib's `Algebra.FormallyUnramified.iff_exists_tensorProduct`).
  Choose such `t i` for every `i`. The comparison map
  `(∏ B i) ⊗[∏ A i] (∏ B i) → ∏ (B i ⊗[A i] B i)` is bijective
  (`ProductPointsDescent.comparison_bijective`), and the preimage of `(t i)` has both
  properties, since they hold in every factor.
- `etale_pi`: if every `B i` is étale over `A i` and free with a basis indexed by the same
  `Fin d`, then `∏ B i` is étale over `∏ A i`. The product is free with the basis
  `ProductPointsDescent.piBasis`, so it is flat and finitely presented as a module, and it is
  formally unramified by `formallyUnramified_pi`. Mathlib's
  `Algebra.Etale.of_formallyUnramified_of_flat` concludes.

The index set `ι` is arbitrary and may be infinite. The uniform finite rank `d` is what
makes `∏ B i` finite and free over `∏ A i` and the comparison map bijective.
