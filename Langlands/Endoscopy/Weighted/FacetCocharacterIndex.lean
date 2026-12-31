import Langlands.Endoscopy.Weighted.FacetIndexBounds
import Langlands.Endoscopy.Weighted.FacetIndexModulus
import Langlands.Endoscopy.Weighted.FacetCocharacterStep
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof
import Langlands.Endoscopy.Weighted.RaoParabolicProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Lower bound for the index under translation by a cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] fixerTopology lieSpaceTop

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {p q : ToralPoint D ℚ}


namespace Chart.Coordinates

variable (f : C.Coordinates) {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {w : D.X →ₗ[ℤ] ℤ}

private theorem parabolic_support (hν : C.InApartment ν w)
    {X : RationalLie.Space C.G} (hX : X ∈ RationalLie.weightsFrom (k := F) (G := C.G) ν 0)
    (a : R) (ha : w (D.datum.root a) < 0) : (f.coords X).2 a = 0 := by
  rw [← Unramified.RaoParabolic.iSup_natCast_weightSpace_eq_weightsFrom_zero
    (k := F) (G := C.G) ν] at hX
  refine Submodule.iSup_induction _ (motive := fun Y => (f.coords Y).2 a = 0) hX ?_ ?_ ?_
  · intro n Y hY
    exact (f.support_of_weight hν hY).2 a (by omega)
  · simp
  · intro Y Z hY hZ
    simp [hY, hZ]

private theorem restrict_lattice (hν : C.InApartment ν w)
    (hd : ∀ a : R, (w (D.datum.root a) : ℚ) = (p - q) (D.datum.root a)) :
    let i := (RationalLie.weightsFrom (k := F) (G := C.G) ν 0).subtype.toAddMonoidHom
    (f.lattice q 0).comap i ≤ (f.lattice p 0).comap i ∧
      (f.lattice q 0).relIndex (f.lattice p 0) =
        ((f.lattice q 0).comap i).relIndex ((f.lattice p 0).comap i) := by
  let V := RationalLie.weightsFrom (k := F) (G := C.G) ν 0
  let i := V.subtype.toAddMonoidHom
  let M := ((f.lattice p 0).comap i).map i
  have hsign (a : R) : 0 < w (D.datum.root a) ↔ q (D.datum.root a) < p (D.datum.root a) := by
    rw [← Int.cast_pos (R := ℚ), hd, LinearMap.sub_apply, sub_pos]
  constructor
  · intro X hX
    change X.val ∈ f.lattice q 0 at hX
    change X.val ∈ f.lattice p 0
    rw [f.mem_lattice] at hX ⊢
    refine ⟨hX.1, fun a => ?_⟩
    rcases le_or_gt (q (D.datum.root a)) (p (D.datum.root a)) with h | h
    · exact (WithTop.coe_le_coe.mpr (sub_le_sub_left h 0)).trans (hX.2 a)
    · have ha : w (D.datum.root a) < 0 := by
        rw [← Int.cast_lt_zero (R := ℚ), hd, LinearMap.sub_apply, sub_neg]
        exact h
      simp [f.parabolic_support hν X.property a ha]
  · have : IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom :=
      (Dynamic.Affine.isClosedSubgroup_unipotentHom ν).isAffineHom
    have hrad : C.radicalLie ν ≤ V := by
      unfold radicalLie V
      rw [LeviKillingPairing.range_unipotentHom,
        ← Unramified.RaoParabolic.iSup_natCast_weightSpace_eq_weightsFrom_zero
          (k := F) (G := C.G) ν]
      refine iSup_le fun n => ?_
      simpa only [Nat.cast_add, Nat.cast_one] using
        (le_iSup (fun m : ℕ => weightSpace ν
          (Gm.powerHom (Spec (CommRingCat.of F)) (m : ℤ))) (n + 1))
    have hsub : f.lattice p 0 ≤ M ⊔ f.lattice q 0 := by
      intro X hX
      obtain ⟨Y, hY⟩ := f.exists_radical_projection hν X
      obtain ⟨hT, hZ⟩ := f.support_of_mem_radicalLie hν Y.property
      rw [f.mem_lattice] at hX
      have hmem : Y.val ∈ f.lattice p 0 := by
        refine (f.mem_lattice p 0 _).mpr ⟨by simp [hT], fun a => ?_⟩
        rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
        · rw [hY a ha]
          exact hX.2 a
        · simp [hZ a ha]
      have hdiff : X - Y.val ∈ f.lattice q 0 := by
        rw [f.mem_lattice]
        simp only [map_sub, Prod.fst_sub, Prod.snd_sub, hT, sub_zero, Pi.sub_apply]
        refine ⟨hX.1, fun a => ?_⟩
        rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
        · simp [hY a ha]
        · rw [hZ a ha, sub_zero]
          have h := le_of_not_gt (mt (hsign a).mpr ha.not_gt)
          exact (WithTop.coe_le_coe.mpr (sub_le_sub_left h 0)).trans (hX.2 a)
      exact AddSubgroup.mem_sup.mpr
        ⟨Y.val, ⟨⟨Y.val, hrad Y.property⟩, hmem, rfl⟩, X - Y.val, hdiff, add_sub_cancel _ _⟩
    have hle : M ≤ f.lattice p 0 := AddSubgroup.map_comap_le _ _
    have he : f.lattice p 0 ⊔ f.lattice q 0 = M ⊔ f.lattice q 0 :=
      le_antisymm (sup_le hsub le_sup_right) (sup_le_sup_right hle _)
    change _ = ((f.lattice q 0).comap i).relIndex ((f.lattice p 0).comap i)
    rw [AddSubgroup.relIndex_comap, ← AddSubgroup.relIndex_sup_right (f.lattice p 0),
      he, AddSubgroup.relIndex_sup_right]

private theorem lattice_index_det (hν : C.InApartment ν w)
    (hd : ∀ a : R, (w (D.datum.root a) : ℚ) = (p - q) (D.datum.root a))
    (T : RationalLie.weightsFrom (k := F) (G := C.G) ν 0 ≃ₗ[F] RationalLie.weightsFrom (k := F) (G := C.G) ν 0)
    (hT : ∀ X, (T X).val ∈ f.lattice p 0 ↔ X.val ∈ f.lattice q 0) :
    ((f.lattice q 0).relIndex (f.lattice p 0) : ℝ) =
      LocalField.residueNormalizedAbsoluteValue F (LinearMap.det T.toLinearMap) := by
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have : FiniteDimensional F (RationalLie.Space C.G) := Lie.finite_lieKernel_of_smooth C.G
  let V := RationalLie.weightsFrom (k := F) (G := C.G) ν 0
  have : IsModuleTopology F V := isModuleTopology_submodule V
  have hclosed : IsClosed (V : Set (RationalLie.Space C.G)) := isClosed_submodule V
  obtain ⟨hle, heq⟩ := f.restrict_lattice hν hd
  obtain ⟨ho, hc, -⟩ := latticeTopology f p 0
  rw [heq]
  exact Iwahori.relIndex_eq_det T _ _ (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
    (ho.preimage continuous_subtype_val) ((latticeTopology f q 0).1.preimage continuous_subtype_val)
    hle hT

end Chart.Coordinates

open Unramified.RaoParabolic in
/-- A cocharacter translated in the contracting direction forces at least
the relative index of the two depth-zero lattices. -/
theorem Iwahori.cocharacterIndexBound : CocharacterIndexBoundStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C b t N p q w _ _ _ hc _ _ hw hd f J ho hj
  obtain ⟨ν, hν⟩ := hc.exists_inApartment (-w) (fun τ χ => by simp [hw])
  have hn (a : R) : ((-w) (D.datum.root a) : ℚ) = (p - q) (D.datum.root a) := by
    simp only [LinearMap.neg_apply, Int.cast_neg, hd, LinearMap.sub_apply, neg_sub]
  obtain ⟨g, hg⟩ := hν.exists_translation (l := q - p) (fun a => by
    rw [hn, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub])
  refine ⟨g.val, Chart.map_fixer_of_translation hg, ?_⟩
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  let : LocallyCompactSpace (rationalPoints C.G) := rationalPoint_locallyCompactSpace F C.G
  let : SecondCountableTopology (rationalPoints C.G) := rationalPoint_secondCountableTopology F C.G
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have hi := Dynamic.Affine.isRepresentedBy_parabolicHom ν
  have hcl := Dynamic.Affine.isClosedSubgroup_parabolicHom ν
  have : IsAffineHom (Dynamic.Affine.parabolicScheme ν).X.hom := hcl.isAffineHom
  have hsm : Smooth (Dynamic.Affine.parabolicScheme ν).X.hom :=
    (dynamicSmooth_ring F C.G ν _ (Dynamic.Affine.parabolicHom ν)).1 hi
  have hQ := isClosed_rationalPoint_subgroup F (Dynamic.parabolic ν) _ hi hcl
  have : LocallyCompactSpace (Dynamic.parabolic ν).rationalPoints := hQ.locallyCompactSpace
  obtain ⟨T, hT, hmod⟩ := exists_linearEquiv_modularCharacter F hsm (Dynamic.parabolic ν)
    _ hi hcl _ (range_targetMapLinear_parabolicHom ν) hQ g
  have he : ∀ X, (T X).val ∈ f.lattice p 0 ↔ X.val ∈ f.lattice q 0 := by
    intro X
    have hmov : ∀ Y : RationalLie.Space C.G, g.val • Y ∈ f.lattice q 0 ↔ Y ∈ f.lattice p 0 := by
      intro Y
      rw [← f.splitBound_iff, C.extend_smul, ← f.splitBound_iff]
      simpa only [show p + (q - p) = q by abel] using
        hg p 0 (GeometricLie.extend (SeparableClosure F) C.G Y).val
    rw [hT, ← hmov, smul_inv_smul]
  have hle := Iwahori.inv_modulus_le_relIndex (Dynamic.parabolic ν).rationalPoints hQ J ho hj g
  rw [hmod, inv_inv, ← f.lattice_index_det hν hn T he] at hle
  exact_mod_cast hle

end Langlands.Endoscopy.Weighted.Facet
