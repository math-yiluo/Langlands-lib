import Langlands.Stabilization.Descent.DescentCentralPair

/-! # A single global cocycle for the local products in descent -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u

/-- Restriction of Galois actions and passage to local geometric points
on the simply connected group and the two centres. -/
structure DescentLocalization
    {Γ S G Λ T H : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
    [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
    [Group Λ] [TopologicalSpace Λ] [Group T] [Group H]
    [MulDistribMulAction Λ T] [MulDistribMulAction Λ H] {E : CoeffComplex Λ}
    (P : DescentCover D S G) (Q : DescentCover E T H) where
  ρ : Λ →* Γ
  continuous : Continuous ρ
  sc : S →* T
  b : D.B →* E.B
  c : D.C →* E.C
  actSC : ∀ σ y, sc (ρ σ • y) = σ • sc y
  actB : ∀ σ y, b (D.β (ρ σ) y) = E.β σ (b y)
  actC : ∀ σ z, c (D.γ (ρ σ) z) = E.γ σ (c z)
  squareB : ∀ y, sc (P.b y) = Q.b (b y)
  squareG : ∀ y, c (D.g y) = E.g (b y)

namespace DescentLocalization

variable {Γ S G Λ T H : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  [Group Λ] [TopologicalSpace Λ] [Group T] [Group H]
  [MulDistribMulAction Λ T] [MulDistribMulAction Λ H] {E : CoeffComplex Λ}
  {P : DescentCover D S G} {Q : DescentCover E T H}
  (L : DescentLocalization P Q)

/-- The homomorphism on cycles for a complex concentrated in degrees `-1,0`. -/
def cycles [Subsingleton D.A] : D.cycles →* E.cycles where
  toFun x := ⟨(1, L.b ∘ x.val.2.1 ∘ L.ρ, L.c x.val.2.2), by
    obtain ⟨_, hx, _, hb, hc⟩ := x.property
    refine ⟨IsLocallyConstant.one, (hx.comp_continuous L.continuous).comp _, ?_, ?_, ?_⟩
    · simp
    · intro σ τ
      have h := congrArg L.b (hb (L.ρ σ) (L.ρ τ))
      rw [Subsingleton.elim (x.val.1 (L.ρ σ, L.ρ τ)) 1] at h
      simpa only [Function.comp_apply, map_one, map_mul, L.actB, Pi.one_apply] using h
    · intro σ
      simpa only [Function.comp_apply, map_mul, L.actC, L.squareG] using
        congrArg L.c (hc (L.ρ σ))⟩
  map_one' := by apply Subtype.ext; ext <;> simp
  map_mul' := by intros; apply Subtype.ext; ext <;> simp

/-- The induced map on the degree-zero classes of the complexes of centres. -/
def onH0 [Subsingleton D.A] : D.H0 →* E.H0 :=
  QuotientGroup.map D.boundaries E.boundaries L.cycles (by
    intro x hx
    change ∃ y, D.boundary y = x.val at hx
    obtain ⟨⟨u,v⟩, h⟩ := hx
    change ∃ y, E.boundary y = (1, L.b ∘ x.val.2.1 ∘ L.ρ, L.c x.val.2.2)
    refine ⟨(1, L.b v), ?_⟩
    have hu : u = 1 := by ext; exact Subsingleton.elim _ _
    rw [← h, hu]
    ext <;> simp [CoeffComplex.boundary, L.actB, L.squareG])

end DescentLocalization

/-- In multiplying two central cocycles the discrepancy in the local
second components comes from a single global class, already on cycles. -/
def DescentCentralProductStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ) [Subsingleton D.A]
    (S G : Type u) [Group S] [Group G] [MulDistribMulAction Γ S] [MulDistribMulAction Γ G]
    (P : DescentCover D S G) (z z' z'' : D.C) (y y' y'' : S),
    (∀ σ, boundary Γ (P.c z * P.π y) σ * boundary Γ (P.c z' * P.π y') σ =
      boundary Γ (P.c z'' * P.π y'') σ) →
    (∀ σ τ, Commute (boundary Γ y σ) (boundary Γ y' τ)) →
    ∃ t : D.cycles, t.val.1 = 1 ∧ t.val.2.2 = z * z' / z'' ∧
      (∀ σ, P.b (t.val.2.1 σ) =
        boundary Γ y σ * boundary Γ y' σ * (boundary Γ y'' σ)⁻¹) ∧
      ∀ (Λ : Type u) [Group Λ] [TopologicalSpace Λ] (E : CoeffComplex Λ) [Subsingleton E.A]
        (T H : Type u) [Group T] [Group H] [MulDistribMulAction Λ T] [MulDistribMulAction Λ H]
        (Q : DescentCover E T H) (L : DescentLocalization P Q)
        (w w' : E.C) (i i' k k' : T) (r r' r'' : E.cycles),
        (∀ σ, boundary Λ k σ ∈ Subgroup.center T) →
        (∀ σ, boundary Λ k' σ ∈ Subgroup.center T) →
        (∀ σ, Commute i (boundary Λ i' σ)) →
        Q.IsPair (L.c z) w (L.sc y) (i * k) r →
        Q.IsPair (L.c z') w' (L.sc y') (i' * k') r' →
        Q.IsPair (L.c z'') (w * w') (L.sc y'') (i * i' * (k' * k)) r'' →
        r * r' / r'' = L.cycles t ∧
          E.classOf r * E.classOf r' / E.classOf r'' = L.onH0 (D.classOf t)

end Langlands.Stabilization.Descent
