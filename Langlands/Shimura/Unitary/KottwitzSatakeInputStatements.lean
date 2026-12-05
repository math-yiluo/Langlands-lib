import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange

/-! # Iwasawa decomposition and the Satake isomorphism on a unitary similitude chart

For a geometric chart `C` of an unramified chart at a prime `p` unramified in `K`, two
propositions about the hyperspecial level of the chart over `ℚ_p` and the integral level over
an unramified extension `F` of `ℚ_p` of degree `r`:

* `IwasawaExponentsExistenceStatement`: every left coset `gK` has an Iwasawa exponent, so
  that `IwasawaExponents` exist for both levels.
* `SatakeIsomorphismStatement`: the normalized Satake transform `satakeTransform` is an
  injective ring homomorphism from the rational spherical Hecke algebra onto
  `rationalSatakeImage`, the functions on cocharacters which are supported on the
  `F`-rational cocharacters, invariant under the relative Weyl group, and rational multiples of
  `δ^{1/2}`.

The relative Weyl group is described in absolute coordinates: `weylAct` is the action of the
absolute Weyl group `∏_τ S_n` on cocharacters, and `IsGaloisFixedWeylElement G w` says that
`w` commutes with the Galois action `cocharPullback n G`. The module states the propositions
and proves nothing. See `KottwitzSatakeInputStatements.md`.
-/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

section Weyl

variable {E : Type u} [Field E] {n : ℕ}

/-- The absolute Weyl group `∏_τ S_n` of the diagonal torus acting on cocharacters: `w τ`
moves the coordinate `k` of the factor `τ` to `w τ k`, and the multiplier coordinate is
fixed. -/
def weylAct (w : (E →+* ℝ) → Equiv.Perm (Fin n)) (a : Cocharacter E n) : Cocharacter E n :=
  (a.1, fun τ k => a.2 τ ((w τ).symm k))

/-- The Weyl element `w` commutes with the action `cocharPullback n G` of the
conjugation-compatible permutation `G` on cocharacters. For `G` a power of the Frobenius
permutation these are the elements of the relative Weyl group. -/
def IsGaloisFixedWeylElement (G : CMPerm (E →+* ℝ)) (w : (E →+* ℝ) → Equiv.Perm (Fin n)) :
    Prop :=
  ∀ a, weylAct w (cocharPullback n G a) = cocharPullback n G (weylAct w a)

variable [NumberField E]

/-- The image of the rational spherical Hecke algebra of an unramified extension of degree `r`
under the normalized Satake transform, for the Frobenius permutation `G`: the functions `ψ`
supported on cocharacters fixed by `G ^ r`, invariant under every Weyl element commuting with
`G ^ r`, and with `ψ a ∈ ℚ · (√p)^{-r ⟨2ρ, a⟩}` for every `a`. -/
def rationalSatakeImage (G : CMPerm (E →+* ℝ)) (p r : ℕ) : Set (Cocharacter E n →₀ ℂ) :=
  {ψ | (∀ a ∈ ψ.support, cocharPullback n (G ^ r) a = a) ∧
    (∀ w, IsGaloisFixedWeylElement (G ^ r) w → ∀ a, ψ (weylAct w a) = ψ a) ∧
    ∀ a, ∃ q : ℚ, ψ a = (q : ℂ) * (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing a)}

end Weyl

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]

section Satake

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type*} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

/-- The normalized Satake transform with residue degree `r` is unital and multiplicative into
the group algebra `ℂ[X_*(T)]`, injective, and has image `rationalSatakeImage` for the
Frobenius permutation selected by `θ`. -/
def IsSatakeIsomorphism (r : ℕ) {J : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents hΦ C e J) : Prop :=
  satakeTransform hΦ C e r I 1 = Finsupp.single 0 1 ∧
    (∀ f g, AddMonoidAlgebra.ofCoeff (satakeTransform hΦ C e r I (f * g)) =
      AddMonoidAlgebra.ofCoeff (satakeTransform hΦ C e r I f) *
        AddMonoidAlgebra.ofCoeff (satakeTransform hΦ C e r I g)) ∧
    Function.Injective (satakeTransform hΦ C e r I) ∧
    Set.range (satakeTransform hΦ C e r I) = rationalSatakeImage (frobeniusCMPerm hΦ θ) p r

end Satake

variable [Module.Finite ℚ A]
variable (σ : SecondKindInvolution E K A) (n : ℕ)
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- **Iwasawa decomposition at the hyperspecial levels** (Cartier, *Representations of
`p`-adic groups: a survey*, Corvallis Part I (1979), §3.5, printed p. 140, `G = P K` for a
special good maximal compact subgroup `K`; Borel, *Automorphic L-functions*, Corvallis
Part II (1979), §6.1, printed p. 35, for the maximal torus of a quasi-split group). Let `0 < n`.
At a prime `p` unramified in `K`, for every unramified chart `c`, every `θ : ℂ → ℚ̄_p` and every
geometric chart `C`, there are Iwasawa exponents for the chart level over `ℚ_p` and for the
integral level of every unramified `FrobeniusExtension`: every coset `gK` is `t u K` for a
unique cocharacter `a` with a point `t` of the diagonal torus whose matrices are `p^a` and an
upper unipotent point `u`. -/
def IwasawaExponentsExistenceStatement : Prop :=
  0 < n → ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (C : GeometricChart c θ),
      Nonempty (IwasawaExponents hΦ C (baseEmbedding p) c.level) ∧
      ∀ (r : ℕ) (X : FrobeniusExtension.{uU} p r),
        Nonempty (IwasawaExponents hΦ C (X.embedding.restrictScalars ℚ)
          (integralLevel C (X.embedding.restrictScalars ℚ)))

/-- **The Satake isomorphism at the hyperspecial levels** (Cartier, Corvallis Part I (1979),
§4.2, formula (19) and Theorem 4.1 with its proof, printed pp. 146–148; Borel, Corvallis
Part II (1979), §6.1 and §7.1, printed pp. 35 and 38–39). Let `0 < n`. At a prime `p`
unramified in `K`, for every unramified chart `c`, every `θ : ℂ → ℚ̄_p` and every geometric
chart `C`, the normalized Satake transform of the chart level over `ℚ_p` (residue degree `1`)
and of the integral level of every `FrobeniusExtension p r` (residue degree `r`) is an
injective ring homomorphism from the rational spherical Hecke algebra onto
`rationalSatakeImage (frobeniusCMPerm hΦ θ) p r`, for every choice of Iwasawa exponents. -/
def SatakeIsomorphismStatement : Prop :=
  0 < n → ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (C : GeometricChart c θ),
      (∀ I : IwasawaExponents hΦ C (baseEmbedding p) c.level,
        IsSatakeIsomorphism hΦ C (baseEmbedding p) 1 I) ∧
      ∀ (r : ℕ) (X : FrobeniusExtension.{uU} p r)
        (I : IwasawaExponents hΦ C (X.embedding.restrictScalars ℚ)
          (integralLevel C (X.embedding.restrictScalars ℚ))),
        IsSatakeIsomorphism hΦ C (X.embedding.restrictScalars ℚ) r I

end Langlands.Shimura.KottwitzLocal
