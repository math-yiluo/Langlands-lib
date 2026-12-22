# Characters, the Cartier dual, and the cup product with `H⁰`

For a commutative group `A` with a distributive action of `Γ = Gal(K/F)`, this file relates
the characters `A →* Kˣ` to the Cartier dual `cartierDual F K (mulRep A) = Hom(A, Kˣ)` of the
representation `mulRep A` (from `Langlands.Endoscopy.Rigid.LevelCocycles`). It also computes the
cup product of a class in `H²(Γ, A)` with a class in `H⁰(Γ, Hom(A, Kˣ))` through the Cartier
pairing. This is the pairing `H²(Γ, A) × H⁰(Γ, X^*(A)) → H²(Γ, Kˣ)` used in Kaletha, *Rigid
inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1, proof of Theorem 3.1.
With a class in `H⁰` the cup product is the push-forward of cocycles along the invariant
character, directly from the definition of the cup product of cochains.

## Characters and the Cartier dual

- `finite_mulRep`: `mulRep A` is finite when `A` is.
- `dualCharacter φ : A →* Kˣ`: the character of an element `φ` of the Cartier dual;
  `dualCharacter_apply` evaluates it.
- `dualCharacter_smul`: the character of a Galois-invariant element of the Cartier dual is
  equivariant, `χ (σ • a) = σ • χ a`.
- `characterDual χ`: the element of the Cartier dual given by a character `χ : A →* Kˣ` (through
  `uliftIntLinearEquivAddHom`), with `dualCharacter_characterDual` (holds by `rfl`) and
  `characterDual_mem_invariants`: an equivariant character gives an invariant element.

So the invariant elements of the Cartier dual are exactly the equivariant characters.

## The cup product with `H⁰`

From here on `K/F` is algebraic (`Algebra.IsIntegral F K`), `A` is finite and `mulRep A` is
smooth.

- `isSmoothRep_cartierDual_mulRep`: the Cartier dual of `mulRep A` is smooth
  (`isSmoothRep_cartierDual`).
- `cupPairing_cohomologyπ_cocycleOfFun`: for a locally constant `2`-cocycle `c : Γ × Γ → A` and a
  class `y ∈ H⁰(Γ, Hom(A, Kˣ))`, the cup product `cupPairing (cartierPairing F K (mulRep A))` (in
  degrees `2 + 0 = 2`) of the class of `c` with `y` is the class in `H²(Γ, Kˣ)` of the
  push-forward `χ_y ∘ c`. Here `χ_y` is the character of the invariant element of `y` given by
  `zeroIso`. Proof: by `cupPairing_cohomologyπ` the cup product is the class of the cup product
  of cocycles, whose cochain `cochainOf_cocycleι_cyclesMap_cupCocycles` computes. A `0`-cocycle
  is the constant cochain whose value is its invariant element
  (`zeroIso_hom_cohomology_class_zero`). That element is fixed by `Γ`, and `cartierPairing_tmul`
  evaluates the pairing of values.
- `cupPairing_cohomologyπ_cocycleOfFun_of_eq`: the same formula with the invariant element of `y`
  given in advance.
- `characterClass χ hχ`: the class in `H⁰(Γ, Hom(A, Kˣ))` of an equivariant character `χ`, with
  `zeroIso_hom_characterClass`: its invariant element is `characterDual χ`.
- `cupPairing_cohomologyπ_cocycleOfFun_characterClass`: the cup product of the class of `c` with
  `characterClass χ hχ` is the class of `χ ∘ c`.
