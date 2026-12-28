import Langlands.Endoscopy.Weighted.InducedCharacterProof
import Langlands.Endoscopy.Weighted.PointedRestriction
import Langlands.Endoscopy.Weighted.UnweightedTransfer

/-! # The ordinary class character of a pointed datum -/

noncomputable section
namespace Langlands.Ngo.PointedDatum

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.Weighted Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.TorusPointsTensorGalois GroupScheme.StarActionIndependence
open LocalDuality GeometricLie Multiplicative
open scoped CategoryTheory.MonObj

universe u i x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

open private RootInduction.pairing_symm RootInduction.compare RootInduction.chart_change
  RootInduction.character_eq from Langlands.Endoscopy.Weighted.InducedCharacterProof

variable {D : BasedDatum.{i,x,y}} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms D.datum D.base} (d : PointedDatum D ρG)

/-- Every change of coordinates by the endoscopic Weyl group lifts to an
ambient automorphism fixing the dual point. -/
theorem lift_rootSet_weyl {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D d.rootSet) :
    ∃ a : D.datum.Aut, a.weightEquiv = w ∧ dualAction D a d.κ = d.κ := by
  rw [d.rootSet_weyl, leviWeyl_univ] at hw
  obtain ⟨v, hv⟩ := hw
  refine ⟨(kappaWeyl D d.κ v).val, (weylInclusion_weight (kappaRootSubdatum D d.κ) v).trans hv, ?_⟩
  have h := kappaWeyl_fixed D d.κ v
  rw [mem_kappaStabilizer, extendedAut, SemidirectProduct.lift_inl] at h
  exact h

private theorem kappa_pair (a : D.datum.Aut) (ha : dualAction D a d.κ = d.κ)
    {z y : D.Y} (h : ∀ x, D.datum.toLinearMap x z = D.datum.toLinearMap (a.weightEquiv x) y) :
    d.κ (ofAdd z) = d.κ (ofAdd y) := by
  have hz : z = a.coweightEquiv y := D.datum.flip.toPerfPair.injective
    (LinearMap.ext fun x => (h x).trans (a.toLinearMap_weightEquiv x y))
  rw [hz, ← dualAction_apply, ha]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π (ambientAction ρG) Set.univ} {e : V ≃ₗ[ℝ] RealCocharacters D}
  {U : LocalLieFamily C e} {X Y : ToralPoint D (SeparableClosure F)}
  {b : RegularParameter π d.parameterAction d.rootSet}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] RootInduction.affineExtension

/-- In an ordinary chart the Galois action on torus characters is induced
by an ambient automorphism fixing the pointed element. -/
theorem chart_action (hx : toralOrbit d.rootSet X = b.val) (hX : ToralRegular X)
    (A : U.OrdinaryChart (d.ambientImage b) X) (g : Gal(K/F)) :
    ∃ a : D.datum.Aut, dualAction D a d.κ = d.κ ∧
      ∀ x, characterLattice.galoisRepresentation F K A.T g (A.characters x) =
        A.characters (a.weightEquiv x) := by
  obtain ⟨⟨w, hw, hact⟩, hval⟩ := A.chart (conjugateToralChart _ _ _ _ _) g
  obtain ⟨v, hv, hvX⟩ := toralOrbit_eq_iff.mp ((b.property.2 g X hx).trans hx.symm)
  obtain ⟨a, ha, hk⟩ := d.lift_rootSet_weyl hv
  let r := d.parameterAction (π.proj g)
  let s := ambientAction ρG (π.proj g)
  have he : v * r.weightEquiv = w * s.weightEquiv := by
    apply RootInduction.compare C hX
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc r.weightEquiv]
      exact mul_mem (leviWeyl_mono (Set.subset_univ _) hv) (mul_mem (d.weight_twist _) (inv_mem hw))
    · intro x
      have h := DFunLike.congr_fun hvX (v (r.weightEquiv x))
      change g (X (r.weightEquiv.symm (v.symm (v (r.weightEquiv x))))) = X (v (r.weightEquiv x)) at h
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
      have h' := hval x
      rw [hact] at h'
      exact h.symm.trans h'.symm
  refine ⟨a * r, ?_, fun x => ?_⟩
  · rw [map_mul, MulAut.mul_apply, show dualAction D r d.κ = d.κ from d.θ_fixes _, hk]
  · change _ = A.characters ((a.weightEquiv * r.weightEquiv) x)
    rw [ha, he]
    apply A.characters.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hact x

/-- Descent of the dual point to the rational centralizer. -/
theorem chart_fixed (hx : toralOrbit d.rootSet X = b.val) (hX : ToralRegular X)
    (A : U.OrdinaryChart (d.ambientImage b) X) :
    ∃ κ : fixedDual (torusAction F K A.T), ∀ z, κ.val (ofAdd z) =
      d.κ (ofAdd (A.cocharacters.symm z)) := by
  refine ⟨⟨d.κ.comp A.cocharacters.symm.toAddMonoidHom.toMultiplicative, ?_⟩, fun _ => rfl⟩
  intro g z
  obtain ⟨a, ha, h⟩ := d.chart_action hx hX A g⁻¹
  apply d.kappa_pair a ha (z := A.cocharacters.symm (torusAction F K A.T g z))
    (y := A.cocharacters.symm z)
  intro x
  rw [RootInduction.pairing_symm, RootInduction.pairing_symm, ← h]
  exact latticePairing_galoisRepresentation_right F K A.T g _ _

variable {p : RegularParameter π (ambientAction ρG) Set.univ}

private theorem kappa_change (hX : ToralRegular X)
    (hYX : toralOrbit d.rootSet Y = toralOrbit d.rootSet X)
    (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (f : B.T ≅ A.T) (hf : CommGroupScheme.groupHom f.hom ≫ A.j = B.j)
    (z : cocharacterLattice (baseChanged F K B.T)) :
    d.κ (ofAdd (B.cocharacters.symm z)) =
      d.κ (ofAdd (A.cocharacters.symm (z ≫ (BC).map f.hom))) := by
  obtain ⟨w, hw, hXY, he⟩ := RootInduction.chart_change A B f hf
  obtain ⟨v, hv, hvX⟩ := toralOrbit_eq_iff.mp hYX
  have hwv : w = v := by
    apply RootInduction.compare C hX w v (mul_mem hw (inv_mem (leviWeyl_mono (Set.subset_univ _) hv)))
    intro x
    have h := DFunLike.congr_fun hvX (v x)
    change Y (v.symm (v x)) = X (v x) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact (hXY x).trans h
  obtain ⟨a, ha, hk⟩ := d.lift_rootSet_weyl (show w ∈ leviWeyl D d.rootSet from hwv.symm ▸ hv)
  apply d.kappa_pair a hk
  intro x
  rw [ha, RootInduction.pairing_symm, RootInduction.pairing_symm, ← he, latticePairing_apply,
    latticePairing_apply, Category.assoc]

/-- A character computed using one lift of the parameter evaluates to the
prescribed inverse character in every chart over the same endoscopic orbit. -/
theorem chart_evaluates (hX : ToralRegular X)
    (hYX : toralOrbit d.rootSet Y = toralOrbit d.rootSet X)
    (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (κ : fixedDual (torusAction F K A.T))
    (hκ : ∀ z, κ.val (ofAdd z) = d.κ (ofAdd (A.cocharacters.symm z))) :
    B.Evaluates (A.character κ) d.unitCharacter := by
  let f : B.T ≅ A.T := CommGroupScheme.isoOfGroupIso (B.hj.isoOfIsRepresentedBy A.hj)
  have hf : CommGroupScheme.groupHom f.hom ≫ A.j = B.j := B.hj.isoOfIsRepresentedBy_hom_comp A.hj
  obtain ⟨_, ⟨hp, -⟩, -⟩ := (torusDuality F K B.T B.hm.1).2 A.T A.hm.1 f.hom
  obtain ⟨κB, hκB, -⟩ := hp κ
  refine ⟨κB, RootInduction.character_eq A B f.hom hf κ κB hκB, fun y => ?_⟩
  have h := d.kappa_change hX hYX A B f hf (B.cocharacters y)
  rw [LinearEquiv.symm_apply_apply, ← hκ, ← hκB] at h
  change ((κB.val (ofAdd (B.cocharacters y)))⁻¹ : ℂˣ).val = ((d.κ (ofAdd y))⁻¹ : ℂˣ).val
  rw [h]

/-- Existence and uniqueness of the ambient class weights for any pointed
datum. No ellipticity condition is imposed. -/
theorem existsUnique_weights (U : LocalLieFamily C e)
    (b : RegularParameter π d.parameterAction d.rootSet) :
    ∃! w : (U.family.data (d.ambientImage b)).C → ℂ,
      ∀ X : ToralPoint D K, toralOrbit d.rootSet X = b.val →
        ∀ A : U.OrdinaryChart (d.ambientImage b) X, A.Evaluates w d.unitCharacter := by
  obtain ⟨X, hx, hX⟩ := b.property.1
  have hw := weylUnitCentralizer _ C.P.toSplitPinning
  obtain ⟨A⟩ := LocalLieFamily.OrdinaryChart.nonempty U hw _ X (d.ambientImage_projects b X hx)
  obtain ⟨κ, hκ⟩ := d.chart_fixed hx hX A
  refine ⟨A.character κ, fun Y hy B => d.chart_evaluates hX (hy.trans hx.symm) A B κ hκ,
    fun w h => (h X hx A).unique (d.chart_evaluates hX rfl A A κ hκ)⟩

variable (U : LocalLieFamily C e) {H : LocalLevi π d.endoscopicAction Set.univ}
  {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H} (W : LocalLieFamily H (es ()))

/-- Assemble the unweighted local diagram for a pair of local Lie families. -/
def unweightedData : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
    π e es d.unitCharacter where
  image := d.ambientImage
  projects := d.ambientImage_projects
  C := C
  U := U
  character b := (d.existsUnique_weights U b).exists.choose
  evaluates b := (d.existsUnique_weights U b).exists.choose_spec
  Ci _ := H
  Ui _ := W

theorem unweightedData_good (hu : U.ComparisonData) (hw : W.ComparisonData) :
    (d.unweightedData (es := es) U W).Good := ⟨hu, fun _ => hw⟩

end Langlands.Ngo.PointedDatum
