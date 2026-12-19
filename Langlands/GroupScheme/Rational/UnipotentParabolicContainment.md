# Containment of a dynamic unipotent subgroup in a dynamic parabolic, by root signs

Module `Langlands.GroupScheme.Rational.UnipotentParabolicContainment`.

## Result

`RelativeRoot.unipotent_le_parabolic_of_nonnegative_rootSupport`: let `G` be an affine group
scheme over a field `k` that is locally of finite type, smooth and connected, let
`i : S ⟶ G` be a homomorphism from a split torus, and let `τ`, `ν` be cocharacters of `S`.
Suppose every relative root `α` of `i` with `⟨α, τ⟩ ≥ 0` also satisfies `⟨α, ν⟩ ≥ 0`. Then

`U_G(τ) ≤ P_G(ν)`

as subgroup functors of `G`, where `U_G(τ)` is the dynamic unipotent subgroup of the cocharacter
`τ` of `G` (through `i`) and `P_G(ν)` the dynamic parabolic of `ν`.

In the classical language of Borel–Tits, the hypothesis says that every root of `P(τ)` is a root
of `P(ν)`. The conclusion is the corresponding inclusion for the unipotent radical `U(τ)`.

## Proof

`U(τ) ≤ P(τ)` (`Dynamic.unipotent_le_parabolic`), and `P(τ) ≤ P(ν)` by the Library criterion
`RelativeRoot.parabolic_le_iff_nonnegative_rootSupport`. That criterion needs dynamic
connectedness, which the Library proves as `dynamicConnected`.
