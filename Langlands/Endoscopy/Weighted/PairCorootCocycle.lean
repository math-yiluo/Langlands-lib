import Langlands.Endoscopy.Weighted.PairCentralizerChart
import Langlands.Endoscopy.Weighted.PairUnramifiedValue
import Langlands.Endoscopy.Weighted.ToralGaloisAction
import Langlands.Endoscopy.Weighted.ScalarInvariant

/-! # A cocycle for the nonsquare coroot class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard LocalDuality Representation
open scoped Classical
open TwistedConjugacy IsLocalRing

section Frobenius
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

/-- An arithmetic lift for comparing position tests with cocycle values. -/
def pairFrobenius : Gal(Ω/F) :=
  (SepClosed.absoluteResidueHom_surjective F Ω
    (Galois.FiniteField.arithmeticFrobenius 𝓀[F])).choose

theorem pairFrobenius_arithmetic : SepClosed.absoluteResidueHom F Ω (pairFrobenius F) =
    Galois.FiniteField.arithmeticFrobenius 𝓀[F] :=
  (SepClosed.absoluteResidueHom_surjective F Ω
    (Galois.FiniteField.arithmeticFrobenius 𝓀[F])).choose_spec

theorem pairFrobenius_restrict : (pairFrobenius F).restrictNormal (L) = positionFrobenius F := by
  apply fixedField_residueHom_injective F
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨x, rfl⟩ := (fixedFieldIntegersEquiv F).surjective z
  have h := (exists_fixedField_arithmeticFrobenius F).choose_spec.2 x
  have he := congrArg (ResidueField.mapEquiv (fixedFieldIntegersEquiv F)) h
  rw [map_pow, ResidueField.mapEquiv_apply, ResidueField.map_residue,
    ResidueField.mapEquiv_apply, ResidueField.map_residue] at he
  have hp : residueHom F (L) (positionFrobenius F) (residue _ (fixedFieldIntegersEquiv F x)) =
      residue _ (fixedFieldIntegersEquiv F x) ^ Nat.card 𝓀[F] := by
    rw [residueHom_apply]
    exact he
  have hres := residueHom_restrict F Ω (L) (pairFrobenius F)
    (residue _ (fixedFieldIntegersEquiv F x))
  rw [(absoluteResidueHom_eq_arithmetic_iff F _).mp (pairFrobenius_arithmetic F)] at hres
  rw [hp]
  exact (residueInclusion F Ω (L)).injective
    (hres.trans (map_pow (residueInclusion F Ω (L)) _ _).symm)

end Frobenius

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
variable {P} {d : ℝ} {n : ℤ}

namespace PairPositions.CentralizerChart
variable (B : P.CentralizerChart)
    (hr : ∀ r ∈ S, ∀ s ∈ S, D.datum.reflectionPerm r s ∈ S)
    (ha : ∀ g, (ρ g).indexEquiv '' S = S)

theorem unramified (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hu : ∀ x, Z x ∈ inertiaFixedField F) : InertiaFixesCharacters B.T := by
  intro τ hτ
  obtain ⟨⟨w, hw, he⟩, hv⟩ := B.chart (conjugateToralChart _ _ _ _ _) τ
  rw [show π.proj τ = 1 from π.inertia hτ, map_one,
    show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one, mul_one] at he
  rw [he] at hv
  have hw1 : w = 1 := ToralGaloisAction.unique P.regular hW (S := S) (T := S) (r := 1)
    ⟨w, hw, (mul_one w).symm⟩ ⟨1, one_mem _, (mul_one _).symm⟩
    (fun χ => (hv χ).trans ((mem_inertiaFixedField_iff F _).mp (hu χ) τ hτ))
  rw [hw1] at he
  have he' : latticeAction B.characters τ = LinearMap.id := he
  apply MonoidHom.mem_ker.mpr
  refine LinearMap.ext fun χ => ?_
  have h := LinearMap.congr_fun he' (B.characters.symm χ)
  simp only [latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply] at h
  simpa using congrArg B.characters h

theorem moved (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value) :
    pairFrobenius F (Z (D.datum.root i)) ≠ Z (D.datum.root i) := by
  intro h
  apply hn
  apply r.isSquare_iff.mpr
  let x : L := ⟨Z (D.datum.root i), hu _⟩
  have hx : positionFrobenius F x = x := by
    rw [← pairFrobenius_restrict]
    exact (L).val.injective (((pairFrobenius F).restrictNormal_commutes (L) x).trans h)
  intro σ
  exact (σ.restrictNormal_commutes (L) x).symm.trans
    (congrArg (L).val ((positionFrobenius_fixed_iff x).mp hx (σ.restrictNormal (L))))

include hr ha in
theorem coroot_cocycle (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hu : ∀ x, Z x ∈ inertiaFixedField F) (ht : ToralPoint.OnePair F Z S i d)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value)
    {c : LeviClasses (U.y b)} (hc : B.corootClass i 1 = B.index c) :
    ∃ z : Cocycle Gal(Ω/F) (Points Ω B.T.toGrp),
      (∀ σ : separableInertia F, z.val σ.val = 1) ∧
      z.val (pairFrobenius F) = atUniformizer F B.T (-B.datum.coroot P.a) ∧
      (classInvariant Ω C.M (U.y b) B.j B.hj (U.orbit b).A c).val = Quotient.mk _ z := by
  have hi (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) :
      torusAction F Ω B.T σ (-B.datum.coroot P.a) = -B.datum.coroot P.a := by
    rw [map_neg, B.action_oriented hr ha ht,
      ite_eq_left ((mem_inertiaFixedField_iff F _).mp (hu _) σ hσ)]
  have hf : torusAction F Ω B.T (pairFrobenius F) (-B.datum.coroot P.a) = - -B.datum.coroot P.a := by
    rw [map_neg, B.action_oriented hr ha ht, ite_eq_right (moved hu r hn)]
  obtain ⟨z, hz, hzi, hzF, hclass⟩ := (B.unramified hW hu).cocycle B.hm.1 _ hi
    (pairFrobenius_arithmetic F) hf
  refine ⟨z, hzi, hzF, ?_⟩
  have he : classInvariant Ω C.M (U.y b) B.j B.hj (U.orbit b).A c = lcClass z hz := by
    apply B.d.injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact ((hclass B.d B.hd).trans ((B.mk_neg_oriented hr ha ht r hn).trans hc)).symm
  exact congrArg Subtype.val he

end PairPositions.CentralizerChart
end LocalLieFamily
end Langlands.Endoscopy.Weighted
