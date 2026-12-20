import Langlands.Endoscopy.Weighted.LocalExponential.TorusBaseChange
import Langlands.LocalFactor.Ramification.Wintenberger.LocalExponential.InertiaField
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # The exponential radius on tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry FontaineWintenberger
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme GroupScheme.MatrixRepresentation GroupScheme.Lie

universe u

set_option backward.isDefEq.respectTransparency false

section Rank

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "T_L" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap K L)) T

set_option maxHeartbeats 800000 in
/-- Transport a splitting to the algebraic closure and count its coordinates. -/
theorem lattice_bound (hb : WaldspurgerGroupBound K G) (j : T.toGrp ⟶ G)
    (hj : IsClosedSubgroup j) (f : L →ₐ[K] AlgebraicClosure K) (hT : IsSplitTorus (T_L).toGrp) :
    WaldspurgerBound K (Module.finrank ℤ (characterLattice T_L))
      (Module.finrank K (Additive (lieKernel G K))) := by
  let : Algebra L (AlgebraicClosure K) := f.toAlgebra
  let : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let b := algebraBaseMap K L
  let c := algebraBaseMap L (AlgebraicClosure K)
  have hbc : c ≫ b = toAlgebraicClosure K := by
    unfold c b algebraBaseMap toAlgebraicClosure
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K L]
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let eχ : characterLattice T_L ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr (CommGroupScheme.isoOfGroupIso e)).trans
      (splitTorus.characterLatticeEquiv L I)).toIntLinearEquiv
  let := Fintype.ofFinite I
  rw [eχ.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  let d : (GroupScheme.baseChange (toAlgebraicClosure K)).obj T.toGrp ≅
      splitTorus (Spec (CommRingCat.of (AlgebraicClosure K))) I :=
    eqToIso (congrArg (fun a => (GroupScheme.baseChange a).obj T.toGrp) hbc.symm) ≪≫
      baseChangeCompIso b c T.toGrp ≪≫ (GroupScheme.baseChange c).mapIso e ≪≫
        splitTorus.baseChangeIso c I
  exact hb I _ ((hj.baseChange (toAlgebraicClosure K)).iso_comp d.symm)

end Rank

section Estimate


variable {K L E : Type u} [NontriviallyNormedField K] [Field E] [Algebra K E] [IsPerfectResidueLocalField K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {T : CommGroupScheme (Spec (CommRingCat.of K))} {p e n : ℕ} [Fact p.Prime] {R : ℝ}

local notation "T_L" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap K L)) T

variable (ρ : MatrixRepresentation T.toGrp (Fin n))

omit [IsPerfectResidueLocalField K] [FiniteDimensional K L] [IsGalois K L] in
private theorem spectral_embedding (f : L →ₐ[K] E) (y : L) : spectralNorm K E (f y) = spectralNorm K L y := by
  unfold spectralNorm
  rw [minpoly.algHom_eq f f.injective]

set_option maxHeartbeats 1200000
private theorem tangent_value_estimate
    (hp : ‖(p : K)‖ < 1)
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (hb : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ (characterLattice T_L) → m * e + 1 < p)
    (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : K)‖)
    (f : L →ₐ[K] E) (hT : IsSplitTorus (T_L).toGrp)
    (X : lieKernel T.toGrp K) (χ : characterLattice T_L) :
    let v := tangentValue (T := T_L) (tangentExtension K L T X)
    spectralNorm K E (f (v χ)) < 1 → spectralNorm K E (f (v χ)) < R := by
  have hff := TorusSurjectionIsogenySection.characterLattice_free_finite (K := L) (T := T_L) hT
  let := hff.1
  let := hff.2
  intro v
  rw [spectral_embedding]
  exact additive_estimate (K := K) (L := L) (M := characterLattice T_L)
    hp he hb hr hr1 hrp (characterLattice.galoisRepresentation K L T)
    v (tangentValue_galois K L T X) χ

private theorem point_value_estimate
    (hp : ‖(p : K)‖ < 1)
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (hb : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ (characterLattice T_L) → m * e + 1 < p)
    (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : K)‖)
    (f : L →ₐ[K] E) (hT : IsSplitTorus (T_L).toGrp)
    (t : AffinePoints T.toGrp K) (χ : characterLattice T_L) :
    let v := pointValue (T := T_L) (rationalBaseChangePoint K L T t)
    spectralNorm K E (f ((v χ).toMul : L) - 1) < 1 → spectralNorm K E (f ((v χ).toMul : L) - 1) < R := by
  have hff := TorusSurjectionIsogenySection.characterLattice_free_finite (K := L) (T := T_L) hT
  let := hff.1
  let := hff.2
  intro v
  have hsub (x : L) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
  rw [hsub, spectral_embedding]
  exact multiplicative_estimate (K := K) (L := L) (M := characterLattice T_L)
    hp he hb hr hr1 hrp (characterLattice.galoisRepresentation K L T)
    v (pointValue_galois K L T t) χ

theorem torus_tangent_estimate
    (hp : ‖(p : K)‖ < 1)
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (hb : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ (characterLattice T_L) → m * e + 1 < p)
    (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : K)‖)
    (f : L →ₐ[K] E) (hT : IsSplitTorus (T_L).toGrp)
    (X : lieKernel T.toGrp K) (z : E)
    (hz : ((ρ.tangentMatrix K X).map (algebraMap K E)).charpoly.IsRoot z)
    (hz1 : spectralNorm K E z < 1) : spectralNorm K E z < R := by
  obtain ⟨χ, rfl⟩ := root_tangentExtension (K := K) (L := L) (T := T) (E := E)
    hT ρ X f z hz
  exact tangent_value_estimate (K := K) (L := L) (T := T) hp he hb hr hr1 hrp f hT X χ hz1

theorem torus_point_estimate
    (hp : ‖(p : K)‖ < 1)
    (he : ∀ z : K, ‖z‖ < 1 → ‖z‖ ^ e ≤ ‖(p : K)‖)
    (hb : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ (characterLattice T_L) → m * e + 1 < p)
    (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : K)‖)
    (f : L →ₐ[K] E) (hT : IsSplitTorus (T_L).toGrp)
    (t : rationalPoints T.toGrp) (z : E)
    (hz : ((ρ.rationalMatrix t).val.map (algebraMap K E)).charpoly.IsRoot z)
    (hz1 : spectralNorm K E (z - 1) < 1) : spectralNorm K E (z - 1) < R := by
  obtain ⟨χ, rfl⟩ := root_pointExtension (K := K) (L := L) (T := T) (E := E)
    hT ρ t f z hz
  exact point_value_estimate (K := K) (L := L) (T := T) hp he hb hr hr1 hrp f hT (rationalAffinePoint t) χ hz1

end Estimate

end Langlands.Endoscopy.Weighted.LocalExp
