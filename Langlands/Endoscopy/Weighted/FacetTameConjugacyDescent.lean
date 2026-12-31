import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.DiagramExistenceTorus
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Descent of a chart torus from the separable closure -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.TameConjugacy

open GroupScheme GaloisPointComparison Nonstandard GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F]
local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝒜" => CommAlgCat.of F K

section Descent

variable {G M : GroupScheme (Spec (CommRingCat.of F))}

/-- A smooth subgroup over the separable closure is contained in a closed subgroup
if its rational points are. -/
private theorem range_le {T U H : GroupScheme (Spec (CommRingCat.of K))}
    [Smooth T.X.hom] {a : T ⟶ H} {b : U ⟶ H} (hb : IsClosedSubgroup b)
    (h : Set.range (rationalPoints.map a) ⊆ Set.range (rationalPoints.map b)) :
    SubgroupFunctor.range a ≤ SubgroupFunctor.range b := by
  obtain ⟨f, hf⟩ := exists_factor_of_rationalPoints_of_isSepClosed a hb (fun x => by
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    exact ⟨y, by rw [← rationalPoints.map_apply, ← rationalPoints.map_apply, hy]⟩)
  rw [SubgroupFunctor.le_def]
  intro U x hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_range.mpr ⟨z ≫ f.hom.hom, by
    rw [← hf, Grp.comp_hom_hom, Category.assoc]⟩

private def conjugatePoints (a : M ⟶ G) (g : Points K G) : Set (Points K G) :=
  Set.range fun z : Points K M => g * M.affinePointsTarget a 𝒜 z * g⁻¹

private theorem mem_conjugatePoints (a : M ⟶ G) (g x : rationalPoints ((BC).obj G)) :
    x ∈ Set.range (rationalPoints.map ((BC).map a ≫ (((BC).obj G).innerIso g).hom)) ↔
      baseChangeCoeffEquiv F K G x ∈ conjugatePoints a (baseChangeCoeffEquiv F K G g) := by
  have ev (z : rationalPoints ((BC).obj M)) : baseChangeCoeffEquiv F K G
      (rationalPoints.map ((BC).map a ≫ (((BC).obj G).innerIso g).hom) z) =
      baseChangeCoeffEquiv F K G g * M.affinePointsTarget a 𝒜 (baseChangeCoeffEquiv F K M z) *
        (baseChangeCoeffEquiv F K G g)⁻¹ := by
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, ← rationalPoints.map_apply,
      ← rationalPoints.map_apply, rationalPoints_map_innerIso]
    change baseChangeCoeffEquiv F K G (g * _ * g⁻¹) = _
    rw [map_mul, map_mul, map_inv, baseChangeCoeffEquiv_map]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (ev z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨(baseChangeCoeffEquiv F K M).symm z, (baseChangeCoeffEquiv F K G).injective ?_⟩
    rw [ev, MulEquiv.apply_symm_apply]
    exact hz

private theorem smul_conjugatePoints (a : M ⟶ G) (g : Points K G)
    (h : ∀ (σ : Gal(K/F)) (x : Points K G), x ∈ conjugatePoints a g → σ • x ∈ conjugatePoints a g)
    (σ : Gal(K/F)) : conjugatePoints a (σ • g) = conjugatePoints a g := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have hz := h σ _ ⟨σ⁻¹ • z, rfl⟩
    rwa [smul_mul', smul_mul', smul_inv', ← DiagramExistence.affinePointsTarget_galois,
      smul_inv_smul] at hz
  · intro x hx
    obtain ⟨z, hz⟩ := h σ⁻¹ _ hx
    refine ⟨σ • z, ?_⟩
    have he := congrArg (fun v => σ • v) hz
    rwa [smul_mul', smul_mul', smul_inv', ← DiagramExistence.affinePointsTarget_galois,
      smul_inv_smul] at he

private theorem galois_range {T : CommGroupScheme (Spec (CommRingCat.of F))} (a : T.toGrp ⟶ G)
    [Smooth ((BC).obj T.toGrp).X.hom] (ha : IsClosedSubgroup ((BC).map a))
    (g : rationalPoints ((BC).obj G))
    (h : ∀ (σ : Gal(K/F)) (x : Points K G), x ∈ conjugatePoints a (baseChangeCoeffEquiv F K G g) →
      σ • x ∈ conjugatePoints a (baseChangeCoeffEquiv F K G g)) (σ : Gal(K/F)) :
    SubgroupFunctor.range (radicalGaloisHom ((BC).map a ≫ (((BC).obj G).innerIso g).hom) σ) =
      SubgroupFunctor.range ((BC).map a ≫ (((BC).obj G).innerIso g).hom) := by
  rw [LocalDuality.NormalizerCocycleRealizationReductionProof.radicalGaloisHom_comp_innerIso,
    SubgroupFunctor.range_iso_comp]
  have he : Set.range (rationalPoints.map ((BC).map a ≫
      (((BC).obj G).innerIso (GaloisPointComparison.rationalConjugate F K G σ g)).hom)) =
      Set.range (rationalPoints.map ((BC).map a ≫ (((BC).obj G).innerIso g).hom)) := by
    ext x
    rw [mem_conjugatePoints, mem_conjugatePoints, baseChangeCoeffEquiv_rationalConjugate]
    exact Set.ext_iff.mp (smul_conjugatePoints a _ h σ) _
  exact le_antisymm (range_le (ha.comp_iso _) he.le) (range_le (ha.comp_iso _) he.ge)

end Descent

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P} {t : Transport R k}

private theorem point_range (C : Chart R P) :
    Set.range C.point = conjugatePoints C.p.inclusion C.g := by
  have ev (z : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
      C.point z = C.g * affinePointsTarget C.p.torus.toGrp C.p.inclusion 𝒜
        (Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K z) * C.g⁻¹ := by
    exact congrArg (fun w => C.g * w * C.g⁻¹)
      (Lie.affineBaseChangeEquiv_target F K C.p.inclusion z)
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K z, (ev z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K).symm z,
      by rw [ev, MulEquiv.apply_symm_apply]⟩

/-- The point set furnished by a realized chart comes from a maximal torus over the
original field. -/
theorem exists_torus (ht : C.Realizes t) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ C.G), IsMaximalTorus s ∧
      Set.range C.point = Set.range (fun z : Points K S.toGrp => z ≫ s.hom.hom) := by
  have : Smooth ((BC).obj C.p.torus.toGrp).X.hom := C.p.isSplitTorus.smooth
  let g := sectionOver K C.g
  have hpt : baseChangeCoeffEquiv F K C.G g = C.g := by
    unfold g
    rw [← DiagramGeometricClassProof.baseChangeCoeffEquiv_symm_eq_sectionOver,
      MulEquiv.apply_symm_apply]
  have hinv := galois_range C.p.inclusion C.p.isMaximalTorus.2.1 g (by
    rw [hpt, ← point_range]
    rintro σ _ ⟨z, rfl⟩
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
    obtain ⟨z', hz', -⟩ := ht.torus τ σ hτ z
    exact ⟨z', hz'.symm⟩)
  have hmax : IsMaximalTorus C.torusIncl := C.p.toSplitPinning.isMaximalTorus.comp_iso _
  obtain ⟨S, s, e, hs, -, he⟩ := hmax.exists_descent_of_overlap_range_eq
    (Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hmax.2.1 hinv)
  refine ⟨S, s, hs, ?_⟩
  have ev (z : Lie.AffinePoints ((BC).obj S.toGrp) K) :
      C.point (z ≫ e.hom.hom.hom) = Lie.affineBaseChangeEquiv F K S.toGrp K z ≫ s.hom.hom := by
    rw [Chart.point_eq, ← Lie.affineBaseChangeEquiv_target, he, Grp.comp_hom_hom, Category.assoc]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    refine ⟨_, ((ev (z ≫ e.inv.hom.hom)).symm.trans ?_)⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · rintro _ ⟨z, rfl⟩
    refine ⟨_, (ev ((Lie.affineBaseChangeEquiv F K S.toGrp K).symm z)).trans ?_⟩
    rw [MulEquiv.apply_symm_apply]

end Langlands.Endoscopy.Weighted.Facet.TameConjugacy
