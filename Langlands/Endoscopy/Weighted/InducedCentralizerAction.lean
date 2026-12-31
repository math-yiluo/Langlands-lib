import Langlands.Endoscopy.Weighted.BaseCountTransfer
import Langlands.Endoscopy.Weighted.RootPairCharacter

/-! # Centralizer character lattices at an induced parameter -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.StarActionIndependence LocalDuality GeometricLie Multiplicative
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open private RootInduction.compare from Langlands.Endoscopy.Weighted.InducedCharacterProof

namespace RootInduction
variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Δ] {π : UnramifiedQuotient F Δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π (σ.comp f) M} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
  {X Y : ToralPoint D (SeparableClosure F)} {b : RegularParameter π (ρ.comp f) S}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)
variable (B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩)
   {Y₀ : B.AtPlace π e} (A : U.OrdinaryChart (E.localImage f b) X)
   (H : Y₀.U.OrdinaryChart (B.restrict.map b) (X.comp B.restrict.e.toLinearMap))

/-- Pull an induced centralizer character back to the original centralizer. -/
def centralizerCharacters : geometricCharacters H.T ≃ₗ[ℤ] geometricCharacters A.T :=
  H.characters.symm.trans (B.restrict.e.trans A.characters)

theorem centralizerCharacters_apply (x : B.H.X) :
    E.centralizerCharacters f B A H (H.characters x) = A.characters (B.restrict.e x) := by
  simp only [centralizerCharacters, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem centralizer_action (g : Gal(K/F)) (x : B.H.X) :
    B.restrict.e (latticeAction H.characters g x) = latticeAction A.characters g (B.restrict.e x) := by
  obtain ⟨⟨w, hw, he⟩, hval⟩ := A.chart (conjugateToralChart _ _ _ _ _) g
  obtain ⟨⟨v, hv, hd⟩, hv'⟩ := H.chart (conjugateToralChart _ _ _ _ _) g
  obtain ⟨u, hu, h⟩ := B.restrict.backward v hv
  have h' (y : B.H.X) : B.restrict.e (v y) = u (B.restrict.e y) := by
    apply u.symm.injective
    rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  let r := ρ (f (π.proj g))
  let s := σ (f (π.proj g))
  have hact (y : B.H.X) : B.restrict.e (latticeAction H.characters g y) =
      (u * r.weightEquiv) (B.restrict.e y) := by
    rw [hd]
    change B.restrict.e (v ((B.η (π.proj g)).weightEquiv y)) = u (r.weightEquiv (B.restrict.e y))
    rw [h', B.action]
    rfl
  have heq : u * r.weightEquiv = w * s.weightEquiv := by
    apply RootInduction.compare C (toralRegular_of_toralOrbit _ A.hx)
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc r.weightEquiv]
      exact mul_mem (leviWeyl_mono E.subset hu) (mul_mem (E.weight_twist _) (inv_mem hw))
    · intro y
      obtain ⟨z, rfl⟩ := B.restrict.e.surjective y
      rw [← hact]
      have hh := hval (B.restrict.e z)
      rw [he] at hh
      exact (hv' z).trans hh.symm
  rw [hact, heq, he]
  rfl

theorem centralizerCharacters_galois (g : Gal(K/F)) (χ : geometricCharacters H.T) :
    E.centralizerCharacters f B A H (characterLattice.galoisRepresentation F K H.T g χ) =
      characterLattice.galoisRepresentation F K A.T g (E.centralizerCharacters f B A H χ) := by
  obtain ⟨x, rfl⟩ := H.characters.surjective χ
  rw [E.centralizerCharacters_apply]
  have he := congrArg A.characters (E.centralizer_action f B A H g x)
  simp only [latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at he
  exact he

end RootInduction
end Langlands.Endoscopy.Weighted
