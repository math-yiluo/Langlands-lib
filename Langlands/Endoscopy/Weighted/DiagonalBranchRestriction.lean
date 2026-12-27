import Langlands.Endoscopy.Weighted.DiagonalBranchEvaluation

/-! # Restriction of the splitting field action at an auxiliary branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.Branch
open Nonstandard Ngo InvariantCoordinates MvPolynomial Langlands.Galois
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

universe u t v'
variable {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q]
  [IsNonarchimedeanLocalField Q] {Γ : Type*} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient Q Γ} {D : BasedDatum} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {R : RootInduction ρ σ S M} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
  {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Type v'} [Group Δ] [Finite Δ]
  {ε : UnramifiedQuotient K Δ} [Algebra B.k (SeparableClosure K)] (P : B.Branch ε)
  (F E : Type*) [Field F] [Field E]
  [Algebra (B.twist.P.deckFixed P.side) F] [IsFractionRing (B.twist.P.deckFixed P.side) F]
  [Algebra (B.twist.P.rationalPatch P.side) E] [IsFractionRing (B.twist.P.rationalPatch P.side) E]

local notation "Ω" => SeparableClosure K
local notation "patch" => B.twist.P.rationalPatch P.side

/-- The given embedding of a branch extended to the function field of the cover. -/
def coverMap : E →+* Ω := IsFractionRing.lift (g := P.chart.toRingHom) P.injective

theorem coverMap_apply (a : patch) : P.coverMap E (algebraMap patch E a) = P.chart a :=
  IsFractionRing.lift_algebraMap (g := P.chart.toRingHom) P.injective a

variable [Algebra F E] [IsScalarTower (B.twist.P.deckFixed P.side) F E]

theorem coverMap_action (τ : Gal(Ω/K)) (a : E) :
    τ (P.coverMap E a) = P.coverMap E (B.twist.P.deckEquiv P.side F E (P.deck (ε.proj τ)) a) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := B.twist.P.rationalPatch P.side) a
  simp only [map_div₀, DiagonalPencil.deckEquiv_apply, coverMap_apply, P.equivariant]

variable (L : Type*) [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F L]

/-- Choose an extension along the separable extension of the cover field. -/
def extensionMap : L →+* Ω :=
  letI := (P.coverMap E).toAlgebra
  haveI : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  (IsSepClosed.lift : L →ₐ[E] Ω).toRingHom

omit [IsScalarTower (B.twist.P.deckFixed P.side) F E]
    [IsFractionRing (B.twist.P.deckFixed P.side) F] [Algebra (B.twist.P.deckFixed P.side) F] in
theorem extensionMap_apply (a : E) :
    P.extensionMap F E L (algebraMap E L a) = P.coverMap E a := by
  let := (P.coverMap E).toAlgebra
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  exact (IsSepClosed.lift : L →ₐ[E] Ω).commutes a

private theorem exists_restriction (τ : Gal(Ω/K)) :
    ∃ g : Gal(L/F), ∀ a, P.extensionMap F E L (g a) = τ (P.extensionMap F E L a) := by
  let i := P.extensionMap F E L
  let := (i.comp (algebraMap F L)).toAlgebra
  let j : L →ₐ[F] Ω := { i with commutes' := fun _ => rfl }
  let j' : L →ₐ[F] Ω :=
    { τ.toAlgHom.toRingHom.comp i with
      commutes' := fun a => by
        change τ (P.extensionMap F E L (algebraMap F L a)) = P.extensionMap F E L (algebraMap F L a)
        rw [IsScalarTower.algebraMap_apply F E L, extensionMap_apply, P.coverMap_action F E,
          AlgEquiv.commutes] }
  obtain ⟨g, hg⟩ := exists_eq_comp_of_normal j j'
  exact ⟨g, fun a => (DFunLike.congr_fun hg a).symm⟩

/-- Restriction to the splitting field, with the embedding fixed by `extensionMap`. -/
def restriction : Gal(Ω/K) →* Gal(L/F) where
  toFun τ := (P.exists_restriction F E L τ).choose
  map_one' := by
    apply AlgEquiv.ext
    intro a
    exact (P.extensionMap F E L).injective ((P.exists_restriction F E L 1).choose_spec a)
  map_mul' τ υ := by
    apply AlgEquiv.ext
    intro a
    apply (P.extensionMap F E L).injective
    rw [AlgEquiv.mul_apply, (P.exists_restriction F E L (τ * υ)).choose_spec,
      (P.exists_restriction F E L τ).choose_spec, (P.exists_restriction F E L υ).choose_spec]
    rfl

theorem restriction_apply (τ : Gal(Ω/K)) (a : L) :
    P.extensionMap F E L (P.restriction F E L τ a) = τ (P.extensionMap F E L a) :=
  (P.exists_restriction F E L τ).choose_spec a

theorem deckProj_restriction (τ : Gal(Ω/K)) :
    B.twist.P.deckProj P.side F E L (P.restriction F E L τ) = P.deck (ε.proj τ) := by
  apply (B.twist.P.deckEquiv P.side F E).injective
  apply AlgEquiv.ext
  intro a
  apply (P.coverMap E).injective
  have h := P.restriction_apply F E L τ (algebraMap E L a)
  rw [B.twist.P.deckProj_apply P.side F E L, extensionMap_apply, extensionMap_apply,
    P.coverMap_action F E] at h
  exact h

variable [Algebra (B.twist.P.rationalPatch P.side) L] [IsScalarTower (B.twist.P.rationalPatch P.side) E L]
    [Algebra B.k L] [IsScalarTower B.k (B.twist.P.rationalPatch P.side) L]

omit [IsScalarTower (B.twist.P.deckFixed P.side) F E]
    [IsFractionRing (B.twist.P.deckFixed P.side) F] [Algebra (B.twist.P.deckFixed P.side) F]
    [Algebra B.k L] [IsScalarTower B.k patch L] in
theorem extensionMap_chart (a : patch) : P.extensionMap F E L (algebraMap patch L a) = P.chart a := by
  rw [IsScalarTower.algebraMap_apply patch E L, extensionMap_apply, coverMap_apply]

/-- The extension as a map over the constant field. -/
def extensionAlg : L →ₐ[B.k] Ω where
  __ := P.extensionMap F E L
  commutes' a := by
    change P.extensionMap F E L (algebraMap B.k L a) = _
    rw [IsScalarTower.algebraMap_apply B.k patch L, extensionMap_chart, AlgHom.commutes]

omit [IsScalarTower (B.twist.P.deckFixed P.side) F E]
    [IsFractionRing (B.twist.P.deckFixed P.side) F] [Algebra (B.twist.P.deckFixed P.side) F] in
theorem extensionAlg_point (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair) :
    (P.extensionAlg F E L).comp (B.twist.P.genericPoint P.side L B.data.T x) =
      point B.data.T (P.values x) := by
  apply point_ext B.data.T
  intro i
  rw [AlgHom.comp_apply, DiagonalPencil.genericPoint_generator, point_generator]
  exact P.extensionMap_chart F E L _

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.Branch
