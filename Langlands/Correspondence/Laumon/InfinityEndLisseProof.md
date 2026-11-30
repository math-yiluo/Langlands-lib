# Proof of lissity at the end `∞` of the affine line

Module `Langlands.Correspondence.Laumon.InfinityEndLisseProof`. The theorem `infinityEndLisse`
proves `InfinityEndLisseStatement` (module `Langlands.Correspondence.Laumon.FourierRanks`), at
its universe parameter: for every finite field `k`, prime `ℓ` different from the characteristic
of `k`, bounded constructible complex `K ∈ Dᵇc(A)⟦ℚ̄_ℓ⟧` on the affine line
`A = (fourierLine k).left` and integer `n`, the sheaf `infinityEndSheaf k ℓ K n` is lisse. That
sheaf is the pullback of the `n`-th cohomology sheaf `𝓗ⁿK = curveCohomologySheaf ℓ A K n`
along `puncturedEndToLine k .infinity`, the map from the punctured henselian trait
`η_∞ = puncturedEnd k .infinity = Spec (endField k)` at `∞` (coordinate `1/x`) to `A`.

Consequently the `if` in the definition of `infinityMonodromy` always takes its first branch:
`infinityMonodromy k ℓ K n` is the monodromy representation of the lisse sheaf
`infinityEndSheaf k ℓ K n`, restricted to the absolute Galois group of `k((1/x))`.

## Proof

`endField k`, the separable closure of `k(t)` in `k((t))`, is a field, so `η_∞` is the spectrum
of a field. The affine line over a field is quasi-compact and locally of finite type over
`Spec k`, hence noetherian (`AlgebraicGeometry.isNoetherian_left` of weil-conjectures, applied to
`fourierLine k`), and its underlying space is noetherian. The theorem
`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField` (module
`Langlands.Correspondence.Laumon.CohomologySheafConstructible`) then applies to the morphism
`puncturedEndToLine k .infinity : Spec (endField k) ⟶ A`: the cohomology sheaf `𝓗ⁿK` is a
constructible `ℓ`-adic sheaf on `A`, its pullback to `η_∞` is constructible, and a
constructible sheaf on the spectrum of a field is lisse.

The proof uses neither the finiteness of `k` nor `ℓ ≠ char k`: the argument holds for every
field `k` and every prime `ℓ`. It does not use `LocalTermsStatement` (module
`Langlands.Correspondence.Laumon.EulerPoincare`) or any other statement of the Library without
proof.

## Axioms

`#print axioms infinityEndLisse` reports `[propext, Classical.choice, Quot.sound]`; so does
`AlgebraicGeometry.isNoetherian_left` at weil-conjectures commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The weil-conjectures theorems behind
`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField` are listed with their axioms in
`CohomologySheafConstructible.md`.
