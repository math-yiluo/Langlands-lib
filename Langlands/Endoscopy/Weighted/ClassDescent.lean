import Langlands.Endoscopy.Weighted.SurvivingClasses
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbitsProof

/-! # From descent at one group representative to the Lie class fibres -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t e l s a b i j k z

/-- Refinement from the rational Levi to the image of its inverse
image in the simply connected cover. -/
structure SCRefinement (G : Type u) [Group G] (ι : Type s) where
  R : Type t
  S : Type t
  V : Type t
  W : Type t
  [levi : Group R]
  [cover : Group S]
  [act : MulAction R V]
  [actSC : MulAction R W]
  incl : R →* G
  incl_injective : Function.Injective incl
  π : S →* R
  C : Set V
  pr : V → W
  X : ι → V
  stable : ∀ r : R, ∀ x ∈ C, r • x ∈ C
  equivariant : ∀ r : R, ∀ x, pr (r • x) = r • pr x
  injective : Set.InjOn pr C
  reps : LieOrbitRepresentatives R C X
  Z : Subgroup R
  central : ∀ r ∈ Z, ∀ x : V, r • x = x
  finite : (π.range ⊔ Z).FiniteIndex

attribute [instance] SCRefinement.levi SCRefinement.cover SCRefinement.act SCRefinement.actSC

namespace SCRefinement

variable {G : Type u} [Group G] {ι : Type s} (A : SCRefinement.{u,t,s} G ι)

abbrev orbit (x : ι) := SCOrbitIndex A.π (A.X x)

def transporter (x : ι) (c : A.orbit x) : G :=
  A.incl (scOrbitTransporter A.π (A.X x) c)

theorem refined :
    LieOrbitRepresentatives A.π.range (A.pr '' A.C) (scOrbitPoint A.π A.pr A.X) :=
  (simplyConnectedOrbits A.π A.C A.pr A.X A.stable A.equivariant A.injective A.reps).1

instance finiteOrbit [Finite ι] (x : ι) : Finite (A.orbit x) := by
  have _ : Finite (Σ x, A.orbit x) :=
    (simplyConnectedOrbits A.π A.C A.pr A.X A.stable A.equivariant A.injective A.reps).2.2
      A.Z A.central A.finite inferInstance
  exact Finite.of_injective (Sigma.mk x : A.orbit x → Σ x, A.orbit x) sigma_mk_injective

noncomputable instance orbitFintype [Finite ι] (x : ι) : Fintype (A.orbit x) := Fintype.ofFinite _

end SCRefinement

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular} {Λ : Type z} [Fintype Λ]

/-- The point contributing to each weighted integral is the refined
representative used in the transfer factor. -/
structure ClassDescent (D : SurvivingClasses P j ι)
    (W : Λ → LieDescentRow.{t,a,b,i,j,k} F) where
  ω : P.R.G →* ℂˣ
  A : ∀ y, SCRefinement.{u,t,s} P.R.G (ι y)
  levi : ∀ y, (A y).incl.range ≤ P.M
  classes : ∀ y L, (Σ x, (A y).orbit x) ≃ (W L).D.C
  embed : ∀ y L, (A y).W ↪ (W L).D.L
  points : ∀ y L c, (W L).D.point (classes y L c) =
    embed y L (scOrbitPoint (A y).π (A y).pr (A y).X c)
  κ : Fin n → ℂˣ

namespace ClassDescent

variable {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}
  (C : ClassDescent D W)

/-- Integral at the descended representative, before division by the
component order. Right conjugation introduces the inverse character. -/
def integral (q : Σ y, ι y) : ℂ :=
  (↑(C.ω (D.g q)) : ℂ)⁻¹ * (P.sums j).integral (D.label q)

def factor (q : Σ y, ι y) : ℂ :=
  (↑(C.ω (D.g q)) : ℂ) * (P.sums j).factor (D.label q)

/-- The integral comparison of §4.4 with the component order cleared. -/
def IntegralExpansion : Prop :=
  ∀ y x, C.integral ⟨y, x⟩ =
    ∑ c, (↑(C.ω ((C.A y).transporter x c)) : ℂ) * ∑ L,
      (W L).scalar * (W L).D.term (W L).m (C.classes y L ⟨x, c⟩)

/-- Transfer at the same refined point, with the possible multiplier
depending on the surviving twist alone. -/
def FactorExpansion : Prop :=
  ∀ y x c L, C.factor ⟨y, x⟩ * (↑(C.ω ((C.A y).transporter x c)) : ℂ) =
    (C.κ y : ℂ) * (W L).factor (C.classes y L ⟨x, c⟩)

omit [∀ y, Fintype (ι y)] [Fintype Λ] in
theorem component (q : Σ y, ι y) :
    (D.index q : ℂ) * P.transferTerm j (D.label q) = C.factor q * C.integral q := by
  have hn : (D.index q : ℂ) ≠ 0 := by exact_mod_cast D.index_ne q
  have hω : (C.ω (D.g q) : ℂ) ≠ 0 := Units.ne_zero _
  unfold InducedRegular.transferTerm factor integral
  rw [← D.index_eq]
  field_simp

theorem refined_term (hJ : C.IntegralExpansion) (hΔ : C.FactorExpansion) (y : Fin n) (x : ι y) :
    (D.index ⟨y,x⟩ : ℂ) * P.transferTerm j (D.label ⟨y,x⟩) =
      ∑ L, ∑ c, (C.κ y : ℂ) * (W L).term (C.classes y L ⟨x,c⟩) := by
  rw [C.component, hJ, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  rw [hΔ y x c L]
  unfold LieDescentRow.term
  ring

/-- Retain the multiplier inside each row if it has not been normalized. -/
def scaled (p : Fin n × Λ) : LieDescentRow.{t,a,b,i,j,k} F :=
  { W p.2 with scalar := (n : ℂ)⁻¹ * (C.κ p.1 : ℂ) * (W p.2).scalar }

omit [∀ y, Fintype (ι y)] [Fintype Λ] in
theorem scaled_cancels (p : Fin n × Λ) (h : (W p.2).Cancels) : (C.scaled p).Cancels := h

end ClassDescent

/-- Equations (2), (5) and (6) of §5.4, with and without absolute
normalization of the descended factor. -/
def ClassDescentStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
    {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular} {Λ : Type z} [Fintype Λ]
    {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}
    (C : ClassDescent D W), P.Comparison → C.IntegralExpansion → C.FactorExpansion →
    LieDescentRow.Groups C.scaled (P.transferTerm j) ∧
    ((∀ y, C.κ y = 1) → LieDescentRow.Groups W (P.transferTerm j))

end Langlands.Endoscopy.Weighted.Unramified
