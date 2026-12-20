import Langlands.Endoscopy.Weighted.DescentParametrization

/-! # The descent family on the rational points of a geometric class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152, with
the lemma of Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §3.8. The
matching locus is the set of rational points of the geometric class of
`exp(Z₀) · η`, stable conjugacy of strongly regular elements being conjugacy by
a geometric element ([9] §1, p. 10). Every such point is
`exp(Z) · yηy⁻¹` with `y ∈ Y_η` and `Z` rational with `y⁻¹ · Z` in the
geometric orbit of `Z₀`, and the family `ϕ(y, Z)` parametrizes the rational
classes of the locus.
-/

namespace Langlands.Endoscopy.Weighted

open TwistedConjugacy

universe u v w r i l

/-- The orbit `N · Z₀` of a Lie algebra element under a subgroup. -/
def lieOrbit {G : Type u} {𝔤 : Type l} [Group G] [MulAction G 𝔤] (N : Subgroup G)
    (Z₀ : 𝔤) : Set 𝔤 :=
  {Z | ∃ n ∈ N, n • Z₀ = Z}

/-- The points of the twisted space that are fixed by `Γ` and conjugate to `p`
by an element of `M`: the rational points of the geometric `M`-class of `p`.
The point `p` itself need not be fixed by `Γ`. -/
def rationalGeometricClass {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)
    (Γ : Type w) [Group Γ] [MulAction Γ X] (M : Subgroup G) (p : X) : Set X :=
  {δ | (∀ γ : Γ, γ • δ = δ) ∧ ∃ g ∈ M, B.conj g p = δ}

/-- W4 §5.4, p. 152, with the lemma of [9] §3.8, for the actual matching
locus. `Γ` acts on the group `G` of geometric points, on the twisted space
`X` compatibly with both translations, and on the Lie algebra `𝔤`; `j`
identifies `R` with the rational points; `η` is rational and `M` is
`Γ`-stable. `I` and `N` are `I_η = Z_M^θ M_η` and `M_η`: `I` lies in the
join of `N` and a subgroup `C` acting trivially on `𝔤` (for `C = Z_M^θ`,
central in `M`). `exp` is equivariant for `G` and `Γ` and injective on the
stable domain `V`. `Z₀ ∈ V` has a `Γ`-stable geometric class
`O = N · Z₀`, and `exp(Z₀) η` is strongly regular in the sense
`Z_M(exp(Z₀) η) ⊆ I_η`. `S y` represents the `M_{yηy⁻¹}(F)`-classes in the
rational class `transportedClass Γ O (t y)`.

Then the locus, the rational points of the geometric `M`-class of
`exp(Z₀) η`, consists of the points `exp(Z) · yηy⁻¹` with `y ∈ Y_η` and
`Z ∈ transportedClass Γ O y`; and the members `ϕ(y, Z)` form a
`DescentFamily`, their centralizers in `M_{yηy⁻¹}(F)` are those of `Z`,
they lie in the locus, and every point of the locus is `M(F)`-conjugate to a
member. -/
def DescentStableClassStatement : Prop :=
  ∀ {G : Type u} {X : Type v} {Γ : Type w} {R : Type r} {Y : Type i} {𝔤 : Type l}
    [Group G] [Group Γ] [MulDistribMulAction Γ G] [MulAction Γ X] [Group R]
    [MulAction G 𝔤] [MulAction Γ 𝔤]
    (B : TwistedSpace G X) (j : R →* G) (M I N C : Subgroup G) (η : X) (t : Y → G)
    (exp : 𝔤 → G) (V : Set 𝔤) (Z₀ : 𝔤) (S : Y → Set 𝔤),
    j.range = fixedGroup Γ G →
    (∀ (γ : Γ) (g : G) (p : X), γ • B.left g p = B.left (γ • g) (γ • p)) →
    (∀ (γ : Γ) (p : X) (g : G), γ • B.right p g = B.right (γ • p) (γ • g)) →
    (∀ γ : Γ, γ • η = η) →
    (∀ γ : Γ, ∀ g ∈ M, γ • g ∈ M) →
    N ≤ I → I ≤ M → (N.subgroupOf I).Normal → I ≤ B.centralizer η →
    I ≤ C ⊔ N → (∀ c ∈ C, ∀ Z : 𝔤, c • Z = Z) →
    TwistRepresentatives Γ M I t →
    (∀ (γ : Γ) (g : G) (Z : 𝔤), γ • (g • Z) = (γ • g) • (γ • Z)) →
    (∀ g : G, ∀ Z ∈ V, g • Z ∈ V) →
    (∀ g : G, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) →
    (∀ γ : Γ, ∀ Z ∈ V, γ • exp Z = exp (γ • Z)) →
    Set.InjOn exp V →
    Z₀ ∈ V →
    (∀ γ : Γ, ∃ n ∈ N, γ • Z₀ = n • Z₀) →
    B.centralizer (B.left (exp Z₀) η) ⊓ M ≤ I →
    let O := lieOrbit N Z₀
    (∀ y, S y ⊆ transportedClass Γ O (t y)) →
    (∀ y, ∀ Z ∈ transportedClass Γ O (t y),
      ∃ Z' ∈ S y, ∃ n ∈ rationalConjugate j N (t y), n • Z' = Z) →
    (∀ y, ∀ Z ∈ S y, ∀ Z' ∈ S y, ∀ n ∈ rationalConjugate j N (t y), n • Z = Z' → Z = Z') →
    let locus := rationalGeometricClass B Γ M (B.left (exp Z₀) η)
    let ϕ : {q : Y × 𝔤 // q.2 ∈ S q.1} → X := fun q => descentPoint B exp η (t q.1.1) q.1.2
    (∀ δ, δ ∈ locus ↔
      ∃ y ∈ twistLocus Γ M I, ∃ Z ∈ transportedClass Γ O y, δ = descentPoint B exp η y Z) ∧
      DescentFamily B ((M.comap j).map j) (fun q => q.1.1) ϕ
        (fun y => rationalConjugate j I (t y)) (fun y => rationalConjugate j N (t y)) ∧
      (∀ q, B.centralizer (ϕ q) ⊓ rationalConjugate j N (t q.1.1) =
        MulAction.stabilizer G q.1.2 ⊓ rationalConjugate j N (t q.1.1)) ∧
      (∀ q, ϕ q ∈ locus) ∧
      ∀ δ ∈ locus, ∃ q, B.IsConjugate ((M.comap j).map j) δ (ϕ q)

end Langlands.Endoscopy.Weighted
