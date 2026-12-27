import Langlands.Endoscopy.Weighted.DiagonalLiftRamification

/-! # The action over the quotient on the normalized chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard
open scoped ValuativeRel DiagonalPencil Pointwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

/-- Over an integral intermediate ring, the normalization is stable under
all field automorphisms over the bottom fraction field. -/
@[instance_reducible] def normalizationAction (C A F L : Type*) [CommRing C] [CommRing A] [Field F] [Field L]
    [Algebra C A] [Algebra.IsIntegral C A] [Algebra A L] [Algebra C L] [IsScalarTower C A L]
    [Algebra C F] [Algebra F L] [IsScalarTower C F L] :
    MulSemiringAction Gal(L/F) (integralClosure A L) where
  smul g x := ⟨g x, by
    have hx : IsIntegral C (x : L) := isIntegral_trans (A := A) _ x.property
    exact (hx.map (g.restrictScalars C).toAlgHom).tower_top⟩
  one_smul x := Subtype.ext rfl
  mul_smul g h x := Subtype.ext rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g x y := Subtype.ext (map_add g (x : L) (y : L))
  smul_one g := Subtype.ext (map_one g)
  smul_mul g x y := Subtype.ext (map_mul g (x : L) (y : L))

/-- The chart map to its normalization in an extension field. -/
def normalizationMap (A L : Type*) [CommRing A] [Field L] [Algebra A L] :
    A →+* integralClosure A L := algebraMap A (integralClosure A L)

section
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    {G H : Type*} [Group G] [Group H] [MulSemiringAction G (integralClosure A L)]
    [MulSemiringAction H A]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    {g : G} {h : H} (he : ∀ a, g • normalizationMap A L a = normalizationMap A L (h • a))

include he in
theorem chartContraction_inertia (hg : g ∈ q.inertia G) : h ∈ (chartContraction q).inertia H := by
  apply Ideal.mem_inertia.mpr
  intro a
  change normalizationMap A L (h • a - a) ∈ q
  rw [map_sub, ← he]
  exact Ideal.mem_inertia.mp hg _

include he in
theorem chartContraction_stabilizer (hg : g ∈ MulAction.stabilizer G q) :
    h ∈ MulAction.stabilizer H (chartContraction q) := by
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  apply Ideal.ext
  intro a
  obtain ⟨a, rfl⟩ := MulAction.surjective h a
  rw [Ideal.smul_mem_pointwise_smul_iff]
  change normalizationMap A L a ∈ q ↔ normalizationMap A L (h • a) ∈ q
  rw [← he]
  exact (hg ▸ (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := q)
    (x := normalizationMap A L a))).symm

end

/-- The decomposition subgroup for an ideal of a chart ring or its normalization. -/
def chartDecomposition {A : Type*} [CommRing A] (q : Ideal A)
    (G : Type*) [Group G] [MulSemiringAction G A] : Subgroup G :=
  MulAction.stabilizer G q

theorem chartDecomposition_mem_iff {A G : Type*} [CommRing A] [Group G]
    [MulSemiringAction G A] (q : Ideal A) {g : G} (hg : g ∈ chartDecomposition q G) (a : A) :
    g • a ∈ q ↔ a ∈ q := by
  have he := MulAction.mem_stabilizer_iff.mp hg
  have h := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := q) (x := a)
  rw [he] at h
  exact h

theorem inertia_le_chartDecomposition {A : Type*} [CommRing A] (q : Ideal A)
    (G : Type*) [Group G] [MulSemiringAction G A] : q.inertia G ≤ chartDecomposition q G :=
  Ideal.inertia_le_stabilizer q

namespace FiniteLift
universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "A" => B.twist.P.rationalPatch true
local notation "C" => B.twist.P.deckFixed true
local notation "N" => integralClosure A U.T

/-- Full Galois action on the normalization of the first chart. -/
scoped instance baseAction : MulSemiringAction Gal(U.T/F) N := by
  have : IsScalarTower C F U.T := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply C A U.T, IsScalarTower.algebraMap_apply A E U.T,
      IsScalarTower.algebraMap_apply F E U.T, ← IsScalarTower.algebraMap_apply C F E,
      ← IsScalarTower.algebraMap_apply C A E]
  exact normalizationAction C A F U.T

theorem baseAction_coe (g : Gal(U.T/F)) (z : N) : ((g • z : N) : U.T) = g z := rfl

theorem baseAction_chart (g : Gal(U.T/F)) (a : A) :
    g • normalizationMap A U.T a =
      normalizationMap A U.T (B.twist.P.deckProj true F E U.T g • a) := by
  apply Subtype.ext
  rw [baseAction_coe, B.twist.P.deck_smul]
  exact B.twist.P.deckProj_on_chart true F E U.T g a

theorem baseAction_vector (g : Gal(U.T/F)) (χ : D.X) :
    U.lift.integralVector (U.lift.descent.action g χ) = g • U.lift.integralVector χ :=
  Subtype.ext (U.lift.descent.evaluate g χ)

theorem baseAction_restrict (τ : Gal(U.T/E)) (a : N) :
    τ.restrictScalars F • a = τ • a := rfl

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]

theorem deckProj_inertia {g : Gal(U.T/F)} (hg : g ∈ q.inertia Gal(U.T/F)) :
    B.twist.P.deckProj true F E U.T g = 1 := by
  have hh := chartContraction_inertia q (U.baseAction_chart g) hg
  rw [B.twist.P.deck_inertia true _ (Ideal.IsPrime.ne_top inferInstance)] at hh
  exact hh

omit [q.IsPrime] in
theorem deckProj_stabilizer {g : Gal(U.T/F)} (hg : g ∈ chartDecomposition q Gal(U.T/F)) :
    B.twist.P.deckProj true F E U.T g ∈
      chartDecomposition (chartContraction q) (rootsOfUnity n B.K) :=
  chartContraction_stabilizer q (U.baseAction_chart g) hg

theorem mem_base_inertia_iff (g : Gal(U.T/F)) :
    g ∈ q.inertia Gal(U.T/F) ↔ ∃ τ ∈ q.inertia Gal(U.T/E), τ.restrictScalars F = g := by
  constructor
  · intro hg
    have h := (B.twist.P.mem_ker_deckProj true F E U.T g).mp (U.deckProj_inertia q hg)
    let τ : Gal(U.T/E) := { g.toRingEquiv with commutes' := h }
    refine ⟨τ, ?_, rfl⟩
    exact Ideal.mem_inertia.mpr fun z => Ideal.mem_inertia.mp hg z
  · rintro ⟨τ, hτ, rfl⟩
    exact Ideal.mem_inertia.mpr fun z => Ideal.mem_inertia.mp hτ z

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
