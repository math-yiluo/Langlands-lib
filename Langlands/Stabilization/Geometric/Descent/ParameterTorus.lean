import Langlands.Stabilization.Geometric.Descent.ParameterAverage
import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.Endoscopy.LocalDuality.EllipticTorus
import Langlands.Endoscopy.LocalDuality.TorusRestrictionProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # The multiplicity in an elliptic torus presentation -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Galois Langlands.Endoscopy.LocalDuality
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular

private theorem torsion_of_fixed_lift {Γ X M N : Type} [Group Γ]
    [AddCommGroup X] [AddCommGroup M] [AddCommGroup N]
    (ρ : Representation ℤ Γ X) (σ : Representation ℤ Γ M) [Finite (Γ ⧸ ρ.ker)]
    (l : X →ₗ[ℤ] M) (hl : ∀ g x, l (ρ g x) = σ g (l x)) (hs : Function.Surjective l)
    (p : M →ₗ[ℤ] N) (h : ∀ x, p (l x) = 0 → (∀ g, ρ g x = x) → x = 0)
    (m : M) (hm : p m = 0) (hfix : ∀ g, σ g m = m) : m ∈ Submodule.torsion ℤ M := by
  let := Fintype.ofFinite (Γ ⧸ ρ.ker)
  let τ := QuotientGroup.lift ρ.ker ρ (le_refl _)
  obtain ⟨x, hx⟩ := hs m
  let y := ∑ q, τ q x
  have hy : l y = Fintype.card (Γ ⧸ ρ.ker) • m := by
    have hq (q : Γ ⧸ ρ.ker) : l (τ q x) = m := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact (hl g x).trans (by rw [hx, hfix])
    simp only [y, map_sum, hq, Finset.sum_const, Finset.card_univ]
  have hz : y = 0 := by
    apply h y (by rw [hy, map_nsmul, hm, smul_zero])
    intro g
    unfold y
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ _ fun q => ?_
    change τ (QuotientGroup.mk g) (τ q x) = τ (QuotientGroup.mk g * q) x
    rw [map_mul]
    rfl
  rw [hz, map_zero] at hy
  refine ⟨⟨(Fintype.card (Γ ⧸ ρ.ker) : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Fintype.card (Γ ⧸ ρ.ker) : ℤ) • m = 0
  rw [natCast_zsmul, ← hy]

variable {F : Type} [Field F] [NumberField F]
  {I G D : GroupScheme (Spec (CommRingCat.of F))}
  {i : I ⟶ G}
  {x : rationalPoints G}

/-- A rational lift of the section to a maximal torus with anisotropic
preimage in the simply connected cover of the derived group. -/
structure EllipticPresentation (x : rationalPoints G) where
  choice : Choice F G
  t : rationalPoints choice.torus.toGrp
  image : rationalPoints.map choice.inclusion t = x
  elliptic : IsEllipticChoice F (AlgebraicClosure F) choice

namespace EllipticPresentation

variable (E : EllipticPresentation x) (hi : (G.pointCentralizer x).IsRepresentedBy i)

local notation "K" => AlgebraicClosure F

omit [NumberField F] in
/-- The torus containing the point lies in its full centralizer. -/
theorem containment : SubgroupFunctor.range E.choice.inclusion ≤ G.pointCentralizer x := by
  obtain ⟨a, t, rfl, _⟩ := E
  change SubgroupFunctor.range a.inclusion ≤ G.pointCentralizer (rationalPoints.map a.inclusion t)
  intro U b hb
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hb
  rw [mem_pointCentralizer, rationalPoints.map_apply, ← Category.assoc,
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

def toCentralizer : E.choice.torus.toGrp ⟶ I := hi.factorHom _ E.containment

omit [NumberField F] in
theorem toCentralizer_comp : E.toCentralizer hi ≫ i = E.choice.inclusion :=
  hi.factorHom_comp _ _

omit [NumberField F] in
theorem maximal [IsSeparated G.X.hom] : IsMaximalTorus (E.toCentralizer hi) := by
  obtain ⟨_, _, hb, hbc⟩ := G.pointCentralizer_isClosedRepresentable x
  apply IsMaximalTorus.of_comp (hi.isClosedSubgroup hb hbc)
  rw [E.toCentralizer_comp]
  exact E.choice.isMaximal

variable (hI : IsConnectedReductive I) (hG : IsConnectedReductive G)

/-- The map from the common torus to the centralizer fundamental group. -/
abbrev liftMap := torusFundamentalMap F K E.choice.torus E.choice.isMaximal.1 I hI
  (E.toCentralizer hi)

/-- Compatibility with the map to the ambient fundamental group. -/
theorem liftMap_comp (ν : E.choice.lattice K) :
    fundamentalGroupMap F K I G hI hG i (E.liftMap hi hI ν) =
      torusFundamentalMap F K E.choice.torus E.choice.isMaximal.1 G hG E.choice.inclusion ν := by
  let hT := E.choice.isMaximal.1.isConnectedReductive_of_fieldSplitting
  have hc := (algebraicFundamentalGroupFunctor F K).2 E.choice.torus.toGrp I G hT hI hG
    (chosenChoice F _ hT) (chosenChoice F _ hI) (chosenChoice F _ hG) (E.toCentralizer hi) i
  rw [E.toCentralizer_comp] at hc
  exact LinearMap.congr_fun hc (torusToFundamental F K E.choice.torus E.choice.isMaximal.1 ν)

include E hi in
theorem surjective : Function.Surjective (fundamentalGroupMap F K I G hI hG i) := by
  intro y
  obtain ⟨ν, hν⟩ := torusFundamentalMap_surjective F K _ E.choice.isMaximal.1 G hG _ torusFundamental
    E.choice.isMaximal y
  exact ⟨E.liftMap hi hI ν, (E.liftMap_comp hi hI hG ν).trans hν⟩

/-- An invariant torus cocharacter with zero image in the ambient fundamental
 group is zero, since its unique coroot lift is invariant. -/
theorem fixed_zero (ν : E.choice.lattice K)
    (hν : torusFundamentalMap F K E.choice.torus E.choice.isMaximal.1 G hG E.choice.inclusion ν = 0)
    (hfix : ∀ g, torusAction F K E.choice.torus g ν = ν) : ν = 0 := by
  let a := E.choice
  let b := chosenChoice F G hG
  have he := (torusFundamental F K a.torus a.isMaximal.1).2.2 G hG a (𝟙 a.torus) ν
  rw [show CommGroupScheme.groupHom (𝟙 a.torus) = 𝟙 a.torus.toGrp from rfl,
    Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at he
  have hz : a.projection K ν = 0 := by
    apply ((algebraicFundamentalGroupComparison F K G hG).1 a b).2.2.1.injective
    rw [map_zero]
    exact he.symm.trans hν
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero (a.corootImage K)).mp hz
  have hm : u = 0 := by
    apply E.elliptic
    intro g
    apply a.corootMap_injective K
    exact (a.corootMap_galois K g u).symm.trans (by rw [hu]; exact hfix g)
  exact hu.symm.trans (by rw [hm, map_zero])

include E hi in
theorem fixed_torsion [IsSeparated G.X.hom] (m : fundamentalGroup F I K hI)
    (hm : fundamentalGroupMap F K I G hI hG i m = 0)
    (hfix : ∀ g, Singular.centreAction hI g m = m) : m ∈ Submodule.torsion ℤ _ := by
  have : Finite (Gal(AlgebraicClosure F/F) ⧸ (torusAction F K E.choice.torus).ker) :=
    Subgroup.quotient_finite_of_isOpen _ (Elliptic.torusAction_open E.choice)
  refine torsion_of_fixed_lift (torusAction F K E.choice.torus) (Singular.centreAction hI)
    (E.liftMap hi hI).toLinearMap (E.liftMap hi hI).isIntertwining
    (torusFundamentalMap_surjective F K _ E.choice.isMaximal.1 I hI _ torusFundamental (E.maximal hi))
    (fundamentalGroupMap F K I G hI hG i) ?_ m hm hfix
  exact fun ν hv => E.fixed_zero hG ν ((E.liftMap_comp hi hI hG ν).symm.trans hv)

include E hi in
/-- Specialization of the twist count to the full centralizer of the section. -/
theorem order [IsSeparated G.X.hom] :
    Finite (twists (dualCentreMap hI hG i)) ∧
      tamagawaFactor (chosenChoice F G hG) * (tamagawaFactor (chosenChoice F I hI))⁻¹ *
        (Nat.card (twists (dualCentreMap hI hG i)) : ℚ) =
          (Nat.card (Obstruction (dualCentreMap hI hG i)) : ℚ) := by
  have : Module.Finite ℤ (fundamentalGroup F I K hI) := (chosenChoice F I hI).atChoice_finite K
  have : Module.Finite ℤ (fundamentalGroup F G K hG) := (chosenChoice F G hG).atChoice_finite K
  exact tamagawa_order (Singular.centreAction hI) (Singular.centreAction hG)
    (Elliptic.centreAction_open (chosenChoice F I hI)) (Elliptic.centreAction_open (chosenChoice F G hG))
    (fundamentalGroupMap F K I G hI hG i) (piMap_galois hI hG i)
    (E.surjective hi hI hG) (E.fixed_torsion hi hI hG)

end EllipticPresentation

namespace HasseData

variable {hI : IsConnectedReductive I} {hG : IsConnectedReductive G}
  (U : HasseData (D := D) hI hG i) (hi : (G.pointCentralizer x).IsRepresentedBy i)
  (E : EllipticPresentation x)
  [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]

include U hi E in
/-- The scalar in (6.6) is the number of rational classes in the adelic class. -/
theorem multiplicity :
    (tamagawaFactor (chosenChoice F G hG) : ℂ) * (tamagawaFactor (chosenChoice F I hI) : ℂ)⁻¹ *
      (Nat.card (twists (dualCentreMap hI hG i)) : ℂ) =
        (Nat.card (AdelicallyConjugateClasses (F := F) x) : ℂ) := by
  rw [U.class_count hi]
  exact_mod_cast (E.order hi hI hG).2

include E in
/-- Pass from the restricted sum with the Tamagawa and twist factors to
the unrestricted sum over rational classes under the termwise phase law. -/
theorem expand {Y : Type*} (a : Y → localKernel (dualCentreRep hI))
    (t : Y → ℂ) (ht : (Function.support t).Finite)
    (v : AdelicallyConjugateClasses (F := F) x → Y → ℂ)
    (hv : ∀ c y, v c y = U.phase hi (a y) c * t y) :
    (tamagawaFactor (chosenChoice F G hG) : ℂ) * (tamagawaFactor (chosenChoice F I hI) : ℂ)⁻¹ *
      (Nat.card (twists (dualCentreMap hI hG i)) : ℂ) *
        (∑ᶠ y, if (lifts (dualCentreMap hI hG i) (a y).val).Nonempty then t y else 0) =
      ∑ᶠ c, ∑ᶠ y, v c y := by
  rw [U.multiplicity hi E, U.sum_rows hi a t ht v hv]

end HasseData

end Langlands.Stabilization.Geometric.Descent.Parameter
