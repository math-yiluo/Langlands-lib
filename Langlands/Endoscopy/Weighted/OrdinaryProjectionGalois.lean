import Langlands.Endoscopy.Weighted.OrdinaryPinnedProjection
import Langlands.Endoscopy.Weighted.OrdinaryCorootPermutation
import Langlands.Endoscopy.Weighted.PinnedGalois
import Langlands.Endoscopy.TransferFactor.SimpleTitsComparisonProof
import Langlands.Endoscopy.Weighted.KostantLiftGalois
import Langlands.Endoscopy.Weighted.KostantBinaryAction

/-! # Galois transport for the conjugated projection -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PinnedProjection
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open LocalDuality TransferFactor GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj GeometricLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000
set_option quotPrecheck false

variable {F E K : Type u} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "GE" => (GroupScheme.baseChange (algebraBaseMap F E)).obj G

/-- View the rational points over the target of the pinning comparison as
geometric points in the coefficient field of its source. -/
def geometric (φ : E ≃ₐ[F] K) (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints ((GroupScheme.baseChange (algebraBaseMap F E)).obj G) ≃* Lie.AffinePoints G K :=
  (basePoints F E G).trans
    { toFun := Lie.affineMap G φ.toAlgHom
      invFun := Lie.affineMap G φ.symm.toAlgHom
      left_inv := fun x => by
        rw [← Lie.affineMap_comp,
          show φ.symm.toAlgHom.comp φ.toAlgHom = AlgHom.id F E from AlgHom.ext φ.symm_apply_apply,
          Lie.affineMap_id]
      right_inv := fun x => by
        rw [← Lie.affineMap_comp,
          show φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id F K from AlgHom.ext φ.apply_symm_apply,
          Lie.affineMap_id]
      map_mul' := map_mul _ }

variable {φ : E ≃ₐ[F] K} (σ : K ≃ₐ[F] K)
local notation "τ" => (φ.trans σ).trans φ.symm

private theorem transport {x y : rationalPoints GE}
    (h : (τ) • basePoints F E G x = basePoints F E G y) :
    σ • geometric φ G x = geometric φ G y := by
  change Lie.affineMap G σ.toAlgHom (Lie.affineMap G φ.toAlgHom (basePoints F E G x)) =
    Lie.affineMap G φ.toAlgHom (basePoints F E G y)
  rw [← h]
  change _ = Lie.affineMap G φ.toAlgHom
    (Lie.affineMap G (τ).toAlgHom (basePoints F E G x))
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp,
    show φ.toAlgHom.comp (τ).toAlgHom = σ.toAlgHom.comp φ.toAlgHom from
      AlgHom.ext fun z => φ.apply_symm_apply (σ (φ z))]

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

private theorem coroot_smul (q : GaloisPinningData F K G) (i : q.rootIndex) (t : Kˣ) :
    σ • basePoints F K G (cocharacterPoint q.toSplitPinning.inclusion (q.toSplitPinning.rootDatum.coroot i) t) =
    basePoints F K G (cocharacterPoint q.toSplitPinning.inclusion
      (q.toSplitPinning.rootDatum.coroot ((q.galoisAction σ).indexEquiv i)) (Units.map σ.toMonoidHom t)) := by
  rw [SimpleTitsComparison.smul_basePoints]
  have he := cocharacterLattice.rationalValue_galoisRepresentation F K q.torus q.inclusion σ
    (q.rootDatum.coroot i) t
  erw [← q.galoisAction_coroot σ i] at he
  exact congrArg (basePoints F K G) he

variable {a : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] {d : GaloisPinningData F K a.cover}
    {p : GaloisPinningData F E G} {c : p.base.support → ℤ}
    {r : KostantRootMaps p.toSplitPinning c} (A : PinnedProjection φ a d p r)

local notation "D" => d.toSplitPinning
local notation "P" => p.toSplitPinning
local notation "πK" => coverPoints F K a
local notation "DK" => (GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover

/-- The image of the Galois discrepancy, expressed on rational points over `E`. -/
def defect : rationalPoints GE := (geometric φ G).symm (πK (A.m * (σ • A.m)⁻¹))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
private theorem smul_projection (z : Lie.AffinePoints a.cover K) :
    σ • πK z = πK (σ • z) := by
  change _ ≫ z ≫ _ = (_ ≫ z) ≫ _
  rw [Category.assoc]

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
private theorem compare {y y' : rationalPoints DK} {x : rationalPoints GE}
    (hd : σ • basePoints F K a.cover y = basePoints F K a.cover y')
    (hp : (τ) • basePoints F E G (A.M.adjust A.t y) = basePoints F E G x) :
    A.defect σ * x * (A.defect σ)⁻¹ = A.M.adjust A.t y' := by
  apply (geometric φ G).injective
  rw [map_mul, map_mul, map_inv, defect, MulEquiv.apply_symm_apply, ← transport σ hp]
  have he (z : rationalPoints DK) : geometric φ G (A.M.adjust A.t z) =
      πK (A.m * basePoints F K a.cover z * A.m⁻¹) := A.points z
  rw [he, he, smul_projection, smul_mul', smul_mul', hd, smul_inv', ← map_mul, ← map_inv,
    ← map_mul]
  apply congrArg πK
  group

local notation "L" => (d.galoisAction σ).indexEquiv.trans A.M.e
local notation "R" => A.M.e.trans (p.galoisAction (τ)).indexEquiv

private theorem compare_coroot (i : d.rootIndex) (t : Eˣ) :
    A.defect σ * cocharacterPoint (P).inclusion (p.rootDatum.coroot ((R) i)) t *
        (A.defect σ)⁻¹ =
      cocharacterPoint (P).inclusion (p.rootDatum.coroot ((L) i)) t := by
  let b := Units.map (φ.trans σ.symm).toMonoidHom t
  have hb : Units.map φ.symm.toRingEquiv.toMonoidHom (Units.map σ.toMonoidHom b) = t := by
    apply Units.ext
    change φ.symm (σ (σ.symm (φ t))) = _
    rw [σ.apply_symm_apply, φ.symm_apply_apply]
  have ht : Units.map (τ).toMonoidHom (Units.map φ.symm.toRingEquiv.toMonoidHom b) = t := by
    apply Units.ext
    change φ.symm (σ (φ (φ.symm (b : K)))) = _
    rw [φ.apply_symm_apply]
    exact congrArg Units.val hb
  have hp := coroot_smul (τ) p (A.M.e i) (Units.map φ.symm.toRingEquiv.toMonoidHom b)
  rw [ht] at hp
  have h := A.compare σ (x := cocharacterPoint (P).inclusion ((P).rootDatum.coroot ((R) i)) t)
    (coroot_smul σ d i b) (by rw [A.M.adjust_coroot]; exact hp)
  rw [A.M.adjust_coroot, hb] at h
  exact h

/-- The defect transports the Galois conjugate of each matched coroot to
the match of its Galois conjugate. -/
def permutation (hd : IsRationalSplitting d)
    (hp : p.galoisAction (τ) ∈ (P).basedRootDatumAut) :
    CorootPermutation P (A.defect σ) where
  e := (R).symm.trans (L)
  pos j := by
    obtain ⟨i, rfl⟩ := (R).surjective j
    rw [Equiv.trans_apply (R).symm (L), Equiv.symm_apply_apply]
    exact (LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
      (P).base (p.galoisAction (τ)) hp _).trans ((A.M.pos i).symm.trans
      ((LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
        (D).base (d.galoisAction σ) (hd.1 σ) i).symm.trans (A.M.pos _)))
  conj j t := by
    obtain ⟨i, rfl⟩ := (R).surjective j
    rw [Equiv.trans_apply (R).symm (L), Equiv.symm_apply_apply]
    exact A.compare_coroot σ i t

theorem galois [IsAlgClosed E] (hd : IsRationalSplitting d)
    (hp : p.galoisAction (τ) ∈ (P).basedRootDatumAut) (i : d.rootIndex) :
    A.M.e ((d.galoisAction σ).indexEquiv i) =
      (p.galoisAction (τ)).indexEquiv (A.M.e i) := by
  have h : (L) ((R).symm ((R) i)) = (R) i := (A.permutation σ hd hp).fixed ((R) i)
  exact (congrArg (L) ((R).symm_apply_apply i)).symm.trans h

open GroupScheme.LocalSplitCell Geometry.Building.SplitIntegralPinning KostantGalois

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem root_unit (f : Ga E ⟶ GE) : basePoints F E G (rootPoint f (Over.mk (𝟙 _)) 1) =
      Lie.affineBaseChangeEquiv F E G E (simpleRootPoint f 1) := by
    have h : rootPoint f (Over.mk (𝟙 _)) 1 = fieldRootPoint f 1 := by
      rw [fieldRootPoint, map_one]
    rw [h]
    change Lie.affineBaseChangeEquiv F E G E
      (AffineWeil.sectionsCoeffEquiv E _ (fieldRootPoint f 1)) = _
    rw [KostantRootMaps.fieldRootPoint_coeff, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
    rfl

private theorem target_unit (ρ : E ≃ₐ[F] E) (hp : PreservesPinning ρ p)
    (hc : ∀ i j : p.base.support, (p.galoisAction ρ).indexEquiv i.val = j.val → c i = c j)
    (i j : p.base.support) (hij : (p.galoisAction ρ).indexEquiv i.val = j.val) :
    ρ • basePoints F E G (rootPoint (r.pos i) (Over.mk (𝟙 _)) 1) =
      basePoints F E G (rootPoint (r.pos j) (Over.mk (𝟙 _)) 1) := by
  have h := point_simpleRootPoint ρ (r.pos i) 1
  rw [map_one, lineConjugate_pos ρ p r hp hc hij] at h
  rw [root_unit, root_unit, ← h, KostantGalois.point, MulEquiv.apply_symm_apply]
  rfl

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem source_unit (hd : IsRationalSplitting d) (i j : (D).base.support)
    (hij : (d.galoisAction σ).indexEquiv i = j.val) :
    σ • basePoints F K a.cover ((D).normalizedSimpleRootParametrizations i).unitPoint =
      basePoints F K a.cover ((D).normalizedSimpleRootParametrizations j).unitPoint := by
  let X := (D).normalizedSimpleRootParametrizations
  have h := hd.2 σ i j (X i).hom (X j).hom hij
    (SimpleTitsComparison.isNormalizedRootHom_hom D (X i))
    (SimpleTitsComparison.isNormalizedRootHom_hom D (X j)) 1
  rw [map_one] at h
  exact h

/-- Under rationality of the source splitting and invariance of the target
pinning and scalings, the projected Galois discrepancy is central. -/
theorem central [IsAlgClosed E] (hd : IsRationalSplitting d)
    (hp : PreservesPinning (τ) p)
    (hc : ∀ i j : p.base.support, (p.galoisAction (τ)).indexEquiv i.val = j.val → c i = c j) :
    πK (A.m * (σ • A.m)⁻¹) ∈ Subgroup.center (Lie.AffinePoints G K) := by
  apply Subgroup.comap_center_le_center (geometric φ G).symm.injective
  apply (A.permutation σ hd hp.based).central
  let s := (d.galoisAction σ).indexEquiv.subtypeEquiv (fun i => hd.1 σ i)
  intro j
  obtain ⟨i, rfl⟩ := (s.trans A.M.base).surjective j
  let x := rootPoint (r.pos (A.M.base (s i))) (Over.mk (𝟙 _)) 1
  refine ⟨x, MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant (P).inclusion _ _
    (r.pos_weight _) _ (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩), ?_, ?_⟩
  · exact fun he => (A.aligned (s i)).nontrivial ((A.aligned (s i)).positive.trans he)
  · have ht := target_unit (r := r) (τ) hp hc (A.M.base i) (A.M.base (s i))
      (A.galois σ hd hp.based i.val).symm
    exact (A.compare σ (x := x) (source_unit σ hd i (s i) rfl)
      (by rw [(A.aligned i).positive]; exact ht)).trans (A.aligned (s i)).positive

end Langlands.Endoscopy.Weighted.PinnedProjection
