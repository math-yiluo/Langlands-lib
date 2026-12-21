import Langlands.Endoscopy.Weighted.ScalarNormalizedFamily
import Langlands.Endoscopy.Weighted.ScalarIntegral
import Langlands.Endoscopy.Weighted.ScalarParameter
import Langlands.Endoscopy.Weighted.LocalPrimeFamily
import Langlands.Endoscopy.Weighted.ScalarGeometricMatch

/-! # Realizing scalar comparison over an unramified extension -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard PrimeDescent
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

set_option backward.isDefEq.respectTransparency.types false

private def modelIdentity {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (B : IntegralModel R K G) : B.Iso B (Iso.refl G) where
  iso := Iso.refl _
  generic_comm := by simp

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S)
  (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure P.K

/-- An upper family with integral model, class and torus comparisons, with the
pinned representative also identified up to rational Levi conjugation. -/
structure ScalarRealization {π' : UnramifiedQuotient P.K Γ} (b' : RegularParameter π' ρ S) where
  upper : LocalLevi π' ρ S
  family : LocalLieFamily upper e
  normalized : family.Normalized
  comparison : U.ScalarComparison b P family b'
  sep : comparison.alignment.sep = Spec.map (CommRingCat.ofHom P.closureEquiv.toRingEquiv.toRingHom)
  pinned : ∃ n : rationalPoints upper.M,
    n • comparison.extension.leviLie (U.y b) = family.y b'

omit [Algebra F L] [IsScalarTower F P.K L] in
private theorem valuation_extension :
    (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation P.K) where
  val_isEquiv_comap := by
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation P.K (algebraMap F P.K x) ≤
        ValuativeRel.valuation P.K (algebraMap F P.K y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

/-- In a degree respecting the unramified quotient and ordinary class periods,
the canonical parameter lift admits all the comparisons at once. -/
theorem scalarRealization_nonempty (hU : U.Normalized)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ])
    (hd : Module.finrank F P.K ≡ 1 [MOD U.scalarPeriod b]) :
    Nonempty (U.ScalarRealization b P (P.parameter hn b)) := by
  have hπ := P.quotient_compatible π hn
  let := valuation_extension P
  let : Algebra Ω L := P.closureEquiv.toAlgHom.toAlgebra
  let : IsScalarTower F Ω L := IsScalarTower.of_algebraMap_eq
    (fun x => (P.closureEquiv.commutes x).symm)
  let : Algebra.IsAlgebraic Ω L := ⟨fun x => by
    obtain ⟨y, rfl⟩ := P.closureEquiv.surjective x
    exact isAlgebraic_algebraMap (A := L) y⟩
  have hC := hU.integral.pinning
  have hI := C.scalarExtension_integral hC hπ P.closureEquiv.surjective P.integral_value
  obtain ⟨W, hW', hs⟩ := U.exists_scalar_normalized hC hπ hU hI
  obtain ⟨X, hx, hX⟩ := b.property.1
  have hy := P.parameter_rep hn hx
  let A := C.scalarAlignment hC hπ
  have hj : A.sep = Spec.map (CommRingCat.ofHom P.closureEquiv.toRingEquiv.toRingHom) := rfl
  obtain ⟨q, hq⟩ := A.scalar_classes P.closureEquiv hj U W hU.levi hW'.levi
    (fun τ => (P.quotient_proj π hn τ).symm) hW hX hx hy (fun _ => rfl) hd
  exact ⟨⟨_, W, hW', ⟨C.scalarComparison hC hπ, A, modelIdentity (C.B.baseChangeValued P.K),
    q, hq⟩, hj, U.scalar_pinned_conjugate hC hπ W hs b _ hx hy (fun _ => rfl)⟩⟩

end Langlands.Endoscopy.Weighted.LocalLieFamily
