import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RepresentationTheory.Basic
import Langlands.Endoscopy.Parameter.LocalGL

/-! # χ-data embeddings of the L-group of a maximal torus

Langlands–Shelstad, *On the definition of transfer factors*, §§2.5–2.6: χ-data on the Weil
group, the cochain `r_p` built from them, Γ-splittings of a matrix model of the L-group with the
dual Tits section, and the admissible embedding `ξ_T(w) = r_p(w) n(ω_T(σ)) × w`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Parameter

universe u v w x y

section Stabilizers

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)

/-- `W_{+α}`: the elements of `W` whose image in `Γ` fixes `α` (LS §2.5). -/
def plusStabilizer (α : X) : Subgroup W where
  carrier := {w | ρ (q w) α = α}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv] at *
    calc ρ (q a)⁻¹ α = ρ (q a)⁻¹ (ρ (q a) α) := by rw [ha]
      _ = α := ρ.inv_self_apply _ _

/-- `W_{±α}`: the elements of `W` whose image in `Γ` sends `α` to `±α` (LS §2.5). -/
def pmStabilizer (α : X) : Subgroup W where
  carrier := {w | ρ (q w) α = α ∨ ρ (q w) α = -α}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
    rcases hb with hb | hb <;> rcases ha with ha | ha <;> simp [hb, ha, map_neg]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv] at *
    rcases ha with ha | ha
    · left
      calc ρ (q a)⁻¹ α = ρ (q a)⁻¹ (ρ (q a) α) := by rw [ha]
        _ = α := ρ.inv_self_apply _ _
    · right
      calc ρ (q a)⁻¹ α = -ρ (q a)⁻¹ (ρ (q a) α) := by rw [ha, map_neg, neg_neg]
        _ = -α := by rw [ρ.inv_self_apply]

/-- χ-data on the Weil side (LS §2.5 (i)–(iii)), for a `Γ`-stable set `R` of nonzero elements
with `-R = R`. Each `χ α` is a function on `W` that is a character on `W_{+α}`; through the
reciprocity isomorphism `W_{+α}^{ab} ≅ F_{+α}^×` this is LS's character of `F_{+α}^×`.
Condition (iii) of LS, that `χ_α` extends the quadratic character of `F_{±α}^×` attached to
`F_{+α}/F_{±α}` when the orbit of `α` is symmetric, says that the transfer of `χ_α` from
`W_{+α}` to `W_{±α}` is the sign character of `W_{±α}/W_{+α}`. Given (i) and (ii), this
transfer is trivial on `W_{+α}`, and its value at any `v` with `σ_v α = -α` is `χ_α(v²)`; so
(iii) is the condition `symmetric`. -/
structure IsWeilChiDatum (R : Finset X) (χ : X → W → ℂˣ) : Prop where
  map_mul : ∀ α ∈ R, ∀ v ∈ plusStabilizer q ρ α, ∀ v' ∈ plusStabilizer q ρ α,
    χ α (v * v') = χ α v * χ α v'
  neg : ∀ α ∈ R, ∀ v ∈ plusStabilizer q ρ α, χ (-α) v = (χ α v)⁻¹
  galois : ∀ α ∈ R, ∀ w, ∀ v ∈ plusStabilizer q ρ α, χ (ρ (q w) α) (w * v * w⁻¹) = χ α v
  symmetric : ∀ α ∈ R, ∀ v, ρ (q v) α = -α → χ α (v * v) = -1

/-- Weil-side χ-data whose characters are continuous on `W_{+α}`. -/
def IsContinuousWeilChiDatum [TopologicalSpace W] (R : Finset X) (χ : X → W → ℂˣ) : Prop :=
  IsWeilChiDatum q ρ R χ ∧ ∀ α ∈ R, Continuous fun v : plusStabilizer q ρ α => χ α v

end Stabilizers

section Transversal

variable {W : Type u} [Group W]

/-- `S ⊆ A` contains exactly one element of each right coset `H a`, `a ∈ A`. -/
def IsRightTransversalIn (H : Subgroup W) (A S : Set W) : Prop :=
  S ⊆ A ∧ ∀ a ∈ A, ∃! t, t ∈ S ∧ a * t⁻¹ ∈ H

open Classical in
/-- The representative in `S` of the right coset `H w`. -/
def cosetRep (H : Subgroup W) (S : Set W) (w : W) : W :=
  if h : ∃ t, t ∈ S ∧ w * t⁻¹ ∈ H then h.choose else 1

/-- The element `u` with `t w = u t'`, where `t'` represents the right coset `H t w` in `S`
(LS (2.5): `w_i w = u_i(w) w_{i'}`). -/
def cosetCocycle (H : Subgroup W) (S : Set W) (t w : W) : W :=
  t * w * (cosetRep H S (t * w))⁻¹

end Transversal

section Cochain

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- The element `z ⊗ α` of `ℂ^× ⊗ X`, as the character `y ↦ z ^ ⟨α, y⟩` of `Y`. With `X` the
characters and `Y` the cocharacters of a torus `T`, this is the point of `T̂ = Hom(Y, ℂ^×)`
attached to `z ⊗ α ∈ ℂ^× ⊗ X^*(T)`. -/
def tensorPoint (z : ℂˣ) (α : X) : Multiplicative Y →* ℂˣ :=
  (zpowersHom ℂˣ z).comp (pair α).toAddMonoidHom.toMultiplicative

variable (R : Finset X) (χ : X → W → ℂˣ)

/-- LS (2.5): `s(u) = χ_α(v₀(u))`, where `v₀ u = v₀(u) v_{i'}` with `v_{i'} ∈ {v₀, v₁}`. -/
def chiSection (α : X) (v₀ v₁ u : W) : ℂˣ :=
  χ α (cosetCocycle (plusStabilizer q ρ α) {v₀, v₁} v₀ u)

/-- LS (2.5): the cochain `r_p(w) = ∏_i s(u_i(w)) ⊗ σ_i⁻¹ α` for the pair of orbits `±O` of
`α`, where `S` lists the representatives `w_i` of `W_{±α} \ W` and `σ_i` is the image of
`w_i`. -/
def orbitCochain (α : X) (S : Finset W) (v₀ v₁ w : W) : Multiplicative Y →* ℂˣ :=
  ∏ t ∈ S, tensorPoint pair
    (chiSection q ρ χ α v₀ v₁ (cosetCocycle (pmStabilizer q ρ α) S t w)) (ρ (q t)⁻¹ α)

/-- The choices of LS §2.5 for all orbits: `Λ` contains one element `α` of each pair `±O` of
`W`-orbits in `R`; `S α` is a set of representatives of `W_{±α} \ W`; `v₀ α ∈ W_{+α}`, and
`{v₀ α, v₁ α}` represents `W_{+α} \ W_{±α}` (so `v₁ α = v₀ α` when the orbit is asymmetric). -/
structure IsChiChoice (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W) : Prop where
  subset : Λ ⊆ R
  orbit : ∀ β ∈ R, ∃! α, α ∈ Λ ∧ ∃ w : W, β = ρ (q w) α ∨ β = -ρ (q w) α
  transversal : ∀ α ∈ Λ, IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S α : Set W)
  v₀_mem : ∀ α ∈ Λ, v₀ α ∈ plusStabilizer q ρ α
  pm_transversal : ∀ α ∈ Λ,
    IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀ α, v₁ α}

/-- The gauge `p` attached to the choices (LS §2.5): `p(β) = 1` exactly when `β = σ_i⁻¹ α`. -/
def choiceGauge (Λ : Finset X) (S : X → Finset W) (β : X) : Prop :=
  ∃ α ∈ Λ, ∃ t ∈ S α, β = ρ (q t)⁻¹ α

open Classical in
/-- LS §2.4: `s_{p₁/p₂}(σ) = ∏_{(p₁)} (-1)^β ∏_{(-p₂)} (-1)^β` for gauges `p₁, p₂` on `R`
(given by the sets where they take the value `1`): the first product is over `β ∈ R` with
`p₁(β) = 1, p₁(σ⁻¹β) = -1, p₂(β) = p₂(σ⁻¹β) = 1`, the second over `β` with
`p₁(β) = p₁(σ⁻¹β) = 1, p₂(β) = -1, p₂(σ⁻¹β) = 1`. -/
def gaugeSign (p₁ p₂ : X → Prop) (σ : Γ) : Multiplicative Y →* ℂˣ :=
  ∏ β ∈ R with (p₁ β ∧ ¬ p₁ (ρ σ⁻¹ β) ∧ p₂ β ∧ p₂ (ρ σ⁻¹ β)) ∨
    (p₁ β ∧ p₁ (ρ σ⁻¹ β) ∧ ¬ p₂ β ∧ p₂ (ρ σ⁻¹ β)), tensorPoint pair (-1) β

/-- LS §2.5: for a gauge `p` on `R`, the cochain `r_p = s_{p/p₀} r_{p₀}`, where `p₀` is the gauge
of the choices and `r_{p₀}` is the product of the orbit cochains. -/
def chiCochain (p : X → Prop) (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W) (w : W) :
    Multiplicative Y →* ℂˣ :=
  gaugeSign ρ pair R p (choiceGauge q ρ Λ S) (q w) *
    ∏ α ∈ Λ, orbitCochain q ρ pair χ α (S α) (v₀ α) (v₁ α) w

end Cochain

section DualSplitting

variable {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) (b : P.Base)

/-- The roots of a root pairing, as a finite set. -/
def pairingRootFinset [Fintype ι] : Finset X := Finset.univ.map P.root

/-- The gauge on the roots attached to a base (LS §2.6): `p(α) = 1` exactly when the coroot
`α^∨`, a root of the dual torus, is positive for the base. -/
def basePositive (α : X) : Prop :=
  ∃ i, P.root i = α ∧ P.coroot i ∈ AddSubmonoid.closure (P.coroot '' b.support)

/-- `u` is a root homomorphism of `grp ∩ (GL_n × 1)` for the character `y` of the dual torus
`j(T̂)`: `j(t) u(c) j(t)⁻¹ = u(t(y) c)`. -/
def IsDualRootHom (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) (y : Y)
    (u : Multiplicative ℂ →* ComplexGL n) : Prop :=
  (∀ c, (u c, (1 : W)) ∈ grp) ∧
    ∀ t c, j t * u c * (j t)⁻¹ = u (ofAdd ((t (ofAdd y) : ℂ) * toAdd c))

/-- A Γ-splitting `(B̂, 𝒯, {X_{α^∨}})` of the dual group in a matrix model `grp ⊆ GL_n(ℂ) × W` of
an L-group (LS §2.6), together with the identification of `𝒯` with `T̂ = Hom(Y, ℂ^×)` for the
maximal torus `T` with root pairing `P` and the Borel subgroup `B ⊇ T` whose base is `b`.

* `j` is an isomorphism of `T̂` onto a maximal torus `𝒯` of the dual group `grp ∩ (GL_n × 1)`,
  whose roots are exactly the coroots of `P`;
* `x i`, for `i` simple, is the root homomorphism `c ↦ exp(c X_{α_i^∨})` of the simple root
  `α_i^∨` of `𝒯` in `B̂`;
* `s₀` is the section `w ↦ 1 × w` of the semidirect product `Ĝ ⋊ W`: a homomorphism whose
  conjugation action preserves `𝒯` and permutes the simple root homomorphisms. -/
structure IsDualSplitting (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (s₀ : W → ComplexGL n) : Prop where
  torus_mem : ∀ t, (j t, (1 : W)) ∈ grp
  injective : Function.Injective j
  centralizer_le : ∀ g : ComplexGL n, (g, (1 : W)) ∈ grp → (∀ t, g * j t = j t * g) →
    g ∈ j.range
  roots_eq : ∀ y' : Y, y' ≠ 0 →
    ((∃ u, u ≠ 1 ∧ IsDualRootHom grp j y' u) ↔ y' ∈ Set.range P.coroot)
  root_hom : ∀ i ∈ b.support, IsDualRootHom grp j (P.coroot i) (x i)
  root_injective : ∀ i ∈ b.support, Function.Injective (x i)
  section_mem : ∀ w, (s₀ w, w) ∈ grp
  section_mul : ∀ w w', s₀ (w * w') = s₀ w * s₀ w'
  section_torus : ∀ w t, ∃ t', s₀ w * j t * (s₀ w)⁻¹ = j t'
  section_root : ∀ w, ∀ i ∈ b.support, ∃ i' ∈ b.support, ∀ c,
    s₀ w * x i c * (s₀ w)⁻¹ = x i' c

/-- `m` is the dual Tits element `n(s_i) = x_i(1) x_{-i}(-1) x_i(1)` of a simple root `α_i^∨` of
`𝒯` (LS §2.1), where `x_{-i}` is a root homomorphism for `-α_i^∨` normalized so that `m` acts on
`𝒯` as the simple reflection. -/
def IsDualSimpleTitsElement (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (i : ι) (m : ComplexGL n) : Prop :=
  ∃ u : Multiplicative ℂ →* ComplexGL n, IsDualRootHom grp j (-P.coroot i) u ∧
    m = x i (ofAdd 1) * u (ofAdd (-1)) * x i (ofAdd 1) ∧
    ∀ t, m * j t * m⁻¹ = j (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative)

/-- `m` is the dual Tits representative `n(ω) = n(s_{i_1}) ⋯ n(s_{i_r})` over a reduced word
`ω = s_{i_1} ⋯ s_{i_r}` in the simple reflections (LS §2.1). -/
def IsDualTitsElement (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (ω : P.weylGroup) (m : ComplexGL n) : Prop :=
  ∃ (l : List b.support) (ms : List (ComplexGL n)),
    (l.map fun i => RootPairing.weylGroup.ofIdx P i).prod = ω ∧
    (∀ l' : List b.support,
      (l'.map fun i => RootPairing.weylGroup.ofIdx P i).prod = ω → l.length ≤ l'.length) ∧
    List.Forall₂ (fun i m' => IsDualSimpleTitsElement grp P j x i m') l ms ∧ m = ms.prod

variable {Γ : Type y} [Group Γ]

/-- `ω = ω_T(σ)` with Tits representative `m`, for `w ↦ σ` (LS §2.6): `Int(n(ω) s₀(w))` acts on
`𝒯` as the transport by `j` of the action of `σ` on `T̂`, `(σ t)(y) = t(σ⁻¹ y)`. -/
def IsGaloisWeylTwist (ρY : Representation ℤ Γ Y) (q : W →* Γ)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) (x : ι → Multiplicative ℂ →* ComplexGL n)
    (s₀ : W → ComplexGL n) (w : W) (ω : P.weylGroup) (m : ComplexGL n) : Prop :=
  IsDualTitsElement grp P b j x ω m ∧
    ∀ t, m * (s₀ w * j t * (s₀ w)⁻¹) * m⁻¹ =
      j (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative)

/-- `c` is the matrix part of an admissible embedding `ξ_T : ᴸT → ᴸG` attached to the χ-data `χ`
(LS §2.6): `ξ_T(w) = r_p(w) n(ω_T(σ)) × w`, with `r_p` the cochain of (2.5) for the gauge `p` of
the base and some choices of representatives. -/
def IsChiEmbedding [Fintype ι] (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y)
    (q : W →* Γ) (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (s₀ : W → ComplexGL n)
    (c : W → ComplexGL n) : Prop :=
  IsWeilChiDatum q ρX (pairingRootFinset P) χ ∧
    ∃ (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W),
      IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ ∧
      ∀ w, ∃ ω m, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m ∧
        c w = j (chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w) *
          m * s₀ w

end DualSplitting

end Langlands.Endoscopy.TransferFactor
