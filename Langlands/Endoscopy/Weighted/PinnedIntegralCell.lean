import Langlands.Endoscopy.Weighted.PinnedCellSteps
import Langlands.Endoscopy.Weighted.IntegralPinnedWeyl
import Langlands.Endoscopy.Weighted.ToralRootIntegrality
import Langlands.Endoscopy.Weighted.RootCoordinateDescent
import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Endoscopy.Weighted.RamifiedIntegralTranslate
import Langlands.Endoscopy.Weighted.RamifiedPoleTransport

/-! # Integral shifted sources and integral defects in a pinned Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Geometry.Building SplitIntegralPinning GroupScheme.LocalSplitCell GeometricLie
open LocalGalois LocalGalois.Separable GroupScheme.GaloisPointComparison LocalModel
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie GroupScheme.Lie.FieldLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 14000

open private KostantRootMaps.unit_mul_mem_iff from Langlands.Endoscopy.Weighted.IntegralPinnedWeyl

namespace LocalLieFamily
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "pin" => C.P.toSplitPinning
local notation "B" => Lie.affineBaseChangeEquiv F Ω C.M Ω
local notation "E" => Lie.kernelBaseChangeLinearEquiv F Ω C.M Ω

/-- Integrality of the positive steps and of the negative shift in a Levi model. -/
structure IntegralCellSteps (A : C.ToralModel) : Prop where
  positive : ∀ a : C.P.base.support, ∀ t : Ω, 0 ≤ ν t →
    B (simpleRootPoint (U.r.pos a) t) ∈ modelPoints A.levi
  lowering : (GenericLie.equiv O _).symm U.r.lowering ∈ A.splitModel.lieLattice

theorem integralCellSteps (h : U.Integral) (A : C.ToralModel) : U.IntegralCellSteps A := by
  classical
  obtain ⟨I, hI, j, φ, hj, hm, hφ⟩ := A.exists_splitTorus
  let φ' := CommGroupScheme.isoOfGroupIso (T := splitTorus.commGroupScheme _ I) φ
  have steps (a : C.P.base.support) : PinnedOrbit.IntegralParameters A.splitModel (U.r.pos a) ∧
      PinnedOrbit.IntegralParameters A.splitModel (U.r.neg a) := by
    have hu : IsUnit (U.c a : 𝒪[F]) := by
      apply isUnit_of_map_unit (IsLocalRing.residue ↥𝒪[F])
      rw [map_intCast]
      exact h.units a
    have hu' : IsUnit (U.c a : O) := by
      rw [← map_intCast (algebraMap ↥𝒪[F] O)]
      exact hu.map _
    refine PinnedOrbit.kostant_integralParameters A.splitModel (A.reductive.baseChange _) j hj hm
      (KostantRootMaps.tangentPinning (p := pin) (c := U.c) U.units) φ' hφ
      (PinnedOrbit.two_ne_zero (p := pin) C.weylM a.val)
      (U.r.tangentMaps U.units) a ?_
    intro z
    rw [KostantRootMaps.tangentPinning_vector, smul_smul]
    exact (A.primitive h.pinning a _).trans (KostantRootMaps.unit_mul_mem_iff _ hu' (U.units a) z)
  constructor
  · intro a t ht
    have he : overField Ω C.M (fieldRootPoint (U.r.pos a) t) = B (simpleRootPoint (U.r.pos a) t) := by
      rw [overField, MulEquiv.trans_apply, KostantRootMaps.fieldRootPoint_coeff,
        simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
      rfl
    rw [← he, overField_mem_modelPoints_iff]
    exact (steps a).1 t ((Facet.integers_iff t).mp ht)
  · rw [KostantRootMaps.lowering, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hn := (steps a).2 1 (Subring.one_mem _)
    have hw := U.r.neg_weight a
    rw [PinnedOrbit.neg_root_eq a] at hw
    rw [PinnedOrbit.rootPoint_iff_tangent A.splitModel (A.reductive.baseChange _) j hj hm
      pin φ' hφ _ _ hw, PinnedOrbit.mem_rootParameterLattice, one_smul] at hn
    exact hn

/-- The shifted source has integral coordinates, including at nonunit roots. -/
theorem IntegralCellSteps.shifted {U : LocalLieFamily C e} {A : C.ToralModel}
    (h : U.IntegralCellSteps A) (z : RegularCartan pin) (he : z.x = C.L.coordinates Z)
    (hZ : ∀ χ, 0 ≤ ν (Z χ)) : E (z.vector + U.r.lowering) ∈ geometricLattice A.levi := by
  rw [mem_geometricLattice_iff_baseChange A.levi O A.reductive.smooth Facet.integers_iff,
    extendedLie, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, map_add]
  exact A.splitModel.lieLattice.add_mem (A.toral_mem hZ (he ▸ z.tangent)) h.lowering

/-- A positive translate of the pinned representative has integral image and
integral defects. Inertia fixing all Cartan coordinates fixes the translate. -/
theorem positiveIntegralTranslate (h : U.Integral) (A : C.ToralModel)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : Odd p)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) :
    ∃ g : Points Ω C.M, g • (GeometricLie.extend Ω C.M (U.y b)).val ∈ geometricLattice A.levi ∧
      (∀ σ ∈ separableInertia F, (∀ χ, σ (Z χ) = Z χ) → σ • g = g) ∧
      (∀ σ : Gal(Ω/F), g * (σ • g)⁻¹ ∈ modelPoints A.levi) ∧
      ∀ σ : Gal(Ω/F), ∃ n : ℕ, Odd n ∧ (g * (σ • g)⁻¹) ^ n = 1 := by
  obtain ⟨z, he, -, T, hG, hL, hx, ha, -⟩ := U.represents b Z hz
  have hZ := (b.integral_iff hz).mp hb
  have H := U.integralCellSteps h A
  let J := (modelPoints A.levi).comap (B).toMonoidHom
  have hj (a : C.P.base.support) (i : C.P.rootIndex) : simpleRootPoint (U.r.pos a) (z.value i) ∈ J := by
    apply H.positive
    change 0 ≤ ν (z.x (toralLinear Ω ((pin).rootDatum.root i)))
    rw [he, ← C.L.root, C.L.coordinates_apply]
    exact hZ _
  have hs (σ : Gal(Ω/F)) (z' : RegularCartan pin)
      (hz' : T.lie (σ • T.lie.symm z.vector) = z'.vector) :
      T.lie (σ • T.lie.symm (z.vector + U.r.lowering)) = z'.vector + U.r.lowering := by
    have hf := RationalPinned.lowering_fixed σ U.r (C.levi.pinned σ) C.weylM U.invariant U.units
    rw [hL] at hz' ⊢
    change Lie.baseChangeGaloisEquiv F Ω C.M σ z.vector = _ at hz'
    change Lie.baseChangeGaloisEquiv F Ω C.M σ (z.vector + U.r.lowering) = _
    rw [map_add, hz', hf]
  obtain ⟨g, hg, hy, hd⟩ := PinnedTransition.exists_positive_translate U.r C.weylM U.units J hj T
    (GeometricLie.extend Ω C.M (U.y b)) hx hs
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [hy, hL]
    exact H.shifted z he hZ
  · intro σ hσ hf
    apply (hd σ).2
    apply T.lie.injective
    obtain ⟨z', hσz, hσx⟩ := ha σ
    rw [hσz, Equiv.apply_symm_apply]
    apply KostantTransition.vector_eq
    rw [hσx, he, show π.proj σ = 1 from π.inertia hσ, map_one,
      show (1 : D.datum.Aut).weightEquiv = 1 from (RootPairing.Equiv.weightHom D.datum).map_one]
    congr 1
    apply LinearMap.ext
    exact hf
  · intro σ
    have hm := (hd σ).1
    change B (T.group _) ∈ modelPoints A.levi at hm
    rwa [hG, MulEquiv.apply_symm_apply] at hm
  · have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
    exact T.odd_of_radical p hp hg

open RationalLie
open scoped RationalLie

/-- At discriminant order one with one exceptional pair, the given rational
orbit contains an integral representative. Its integral geometric class is
transitive over the maximal unramified extension. -/
theorem exists_unramifiedIntegralOrbit_of_one (h : U.Integral) (A : C.ToralModel)
    (hr : ∀ a ∈ S, ∀ b ∈ S, D.datum.reflectionPerm a b ∈ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) {i : D.I}
    (ht : ToralPoint.OnePair F Z S i (1/2))
    (ho : FML.ord F (lieDiscriminant F (U.y b)) = 1) :
    ∃ a : rationalPoints C.M, UnramifiedIntegralOrbit A.levi (a • U.y b) := by
  obtain ⟨R⟩ := U.ramifiedDiagonalization h A hr p hw hz hb ht
  have hp := LocalLevi.ToralModel.RamifiedDiagonalization.odd (C := C) p R.a
  obtain ⟨g, hy, hf, hd, hn⟩ := U.positiveIntegralTranslate h A p hp hz hb
  have H : OddInertiaPosition A.levi R.Q g := by
    refine ⟨fun σ hσ he => hf σ hσ ?_, hd, fun σ _ => hn σ⟩
    rw [R.root_eq] at he
    exact ht.inertia_fixes_of_root ((b.integral_iff hz).mp hb) hr p hw hz hσ he
  obtain ⟨a, ha⟩ := H.exists_integral A.reductive (U.y b) hy
  exact ⟨a, U.unramifiedIntegralOrbit_of_one h A hr p hw hz hb ht ho ha
    ⟨_, (GeometricLie.extend_smul Ω C.M a (U.y b)).symm⟩⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
