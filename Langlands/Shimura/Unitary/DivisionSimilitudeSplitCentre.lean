import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.Shimura.Unitary.SimilitudeScalarTorus
import Langlands.Shimura.Unitary.SimilitudeUnitsEmbedding

/-!
# The rational split component of a division similitude group

Every split torus in the unit group of a division algebra acts by
scalars. In the similitude group the multiplier of that action is the
square of the scalar. Thus the rational scalar torus is the split
component for the division similitude group.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open Langlands.GroupScheme
open FiniteAlgebraUnits (exists_torusCoefficientElement_ne_zero
  torusCoefficientElement_eigen_affine)

variable {k A : Type} [Field k] [Ring A] [Algebra k A]
  {d : ℕ} (b : Module.Basis (Fin d) k A) (σ : AlgebraInvolution k A)

local notation "R" => CommRingCat.of k
local notation "G" => groupScheme b σ
local notation "S₀" => (Gm (Spec R)).toGrp

private theorem affinePointsEquiv_toAlgebraUnits
    (B : CommAlgCat R) (x : (G).affinePoints B) :
    FiniteAlgebraUnits.affinePointsEquiv b B ((G).affinePointsTarget (toAlgebraUnits b σ) B x) =
      (affinePointsEquiv b σ B x).val.1 := by
  change Corepresented.affinePointsEquiv (FiniteAlgebraUnits.functor k A)
    (FiniteAlgebraUnits.corepresentableBy b) B (x ≫ (toAlgebraUnits b σ).hom.hom) = _
  rw [toAlgebraUnits, Corepresented.groupSchemeMap_affinePoints]
  rfl

private theorem baseChangeMap_scalarSimilitude {B B' : CommAlgCat R} (f : B ⟶ B')
    (z : Bˣ) :
    σ.baseChangeMap f ((σ.baseChange B).scalarSimilitude z) =
      (σ.baseChange B').scalarSimilitude (Units.map f.hom.toRingHom.toMonoidHom z) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact changeCoefficients_scalar f.hom z.val
  · exact _root_.map_pow (Units.map f.hom.toRingHom.toMonoidHom) z 2

private theorem affine_exists_scalarLift
    (B : CommAlgCat R) (x : (G).affinePoints B) (c : Bˣ)
    (hc : affinePointsEquiv b σ B x = (σ.baseChange B).scalarSimilitude c) :
    ∃ v : GroupScheme.affinePoints S₀ B, v ≫ (scalarTorus b σ).hom.hom = x := by
  let T := (algSpec R).obj (op B)
  let e := (Corepresented.affineSectionsIso B).inv
  let w := Units.map e.hom.toRingHom.toMonoidHom c
  let v : T ⟶ (Gm (Spec R)).X := (Gm.pointsEquiv (Spec R) T).symm w
  refine ⟨v, (pointsEquiv b σ T).injective ?_⟩
  change pointsEquiv b σ T (v ≫ (scalarTorus b σ).hom.hom) = pointsEquiv b σ T x
  have hx := @Corepresented.pointsEquiv_eq_affinePointsEquiv R
    (AlgebraInvolution.similitudeFunctor.{0, 0, 0} σ) (σ.similitudeCoordinateAlgebra b)
    (σ.similitudeCorepresentableBy b) B x
  change pointsEquiv b σ T x = σ.baseChangeMap e (affinePointsEquiv b σ B x) at hx
  rw [hc, baseChangeMap_scalarSimilitude] at hx
  rw [scalarTorus_points, hx]
  exact congrArg ((σ.baseChange ((algΓ R).obj T).unop).scalarSimilitude)
    ((Gm.pointsEquiv (Spec R) T).apply_symm_apply w)

variable [Nontrivial A]

private theorem splitTorusPoint_isScalar (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    {I : Type} [Fintype I] (i : splitTorus (Spec R) I ⟶ G)
    (B : CommAlgCat R) (x : (splitTorus (Spec R) I).affinePoints B) :
    ∃ c : Bˣ, affinePointsEquiv b σ B ((splitTorus (Spec R) I).affinePointsTarget i B x) =
      (σ.baseChange B).scalarSimilitude c := by
  classical
  let j := i ≫ toAlgebraUnits b σ
  obtain ⟨m, index, hy⟩ := exists_torusCoefficientElement_ne_zero b I j
  let y := FiniteAlgebraUnits.torusCoefficientElement b I j m index
  let t := splitTorus.algebraPointsEquiv I B x
  let c := splitTorus.exponentValue I t (Multiplicative.ofAdd m)
  let g := affinePointsEquiv b σ B ((splitTorus (Spec R) I).affinePointsTarget i B x)
  have hpoint : FiniteAlgebraUnits.affinePointsEquiv b B (x ≫ j.hom.hom) = g.val.1 := by
    rw [show x ≫ j.hom.hom =
        (G).affinePointsTarget (toAlgebraUnits b σ) B
          ((splitTorus (Spec R) I).affinePointsTarget i B x)
      from (Category.assoc _ _ _).symm, affinePointsEquiv_toAlgebraUnits]
  have h := torusCoefficientElement_eigen_affine b I j m index B t
  rw [show (splitTorus.algebraPointsEquiv I B).symm t = x
    from (splitTorus.algebraPointsEquiv I B).symm_apply_apply x] at h
  erw [hpoint] at h
  have hyu : IsUnit ((1 : B) ⊗ₜ[k] y) :=
    (hdiv y hy).map (Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A)
  have hu : g.val.1⁻¹ = scalarUnits (A := B ⊗[k] A) c := by
    apply Units.ext
    apply hyu.mul_left_cancel
    change ((1 : B) ⊗ₜ[k] y) * (g.val.1⁻¹ : (B ⊗[k] A)ˣ).val =
      ((1 : B) ⊗ₜ[k] y) * algebraMap B (B ⊗[k] A) c
    rw [h, _root_.Algebra.smul_def, _root_.Algebra.commutes]
  refine ⟨c⁻¹, (σ.baseChange B).underlyingUnit_injective ?_ ?_⟩
  · exact Algebra.TensorProduct.includeLeft_injective (S := B) (algebraMap k A).injective
  · change g.val.1 = scalarUnits (A := B ⊗[k] A) c⁻¹
    rw [_root_.map_inv, ← hu, inv_inv]

variable [Infinite k]

/-- Every split torus mapping to the division similitude group factors through
the actual scalar torus, even when its homomorphism has a kernel. -/
theorem exists_factor_scalarTorus (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    {T : GroupScheme (Spec R)} (hT : IsSplitTorus T) (i : T ⟶ G) :
    ∃ f : T ⟶ S₀, f ≫ scalarTorus b σ = i := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let := Fintype.ofFinite I
  let j := e.inv ≫ i
  let B := CommAlgCat.of R k
  let s := scalarTorus b σ
  have hs : IsClosedImmersion s.hom.hom.left := scalarTorus_isClosedSubgroup b σ
  have hmon : Mono s.hom.hom := Over.mono_of_mono_left _
  have hk (x : rationalPoints (splitTorus (Spec R) I)) :
      ∃ y : rationalPoints S₀, y ≫ s.hom.hom = x ≫ j.hom.hom := by
    let u := GaloisPointComparison.rationalCoeffEquiv k (splitTorus (Spec R) I) x
    obtain ⟨c, hc⟩ := splitTorusPoint_isScalar b σ hdiv j B u
    obtain ⟨v, hv⟩ := affine_exists_scalarLift b σ B _ c hc
    refine ⟨(GaloisPointComparison.rationalCoeffEquiv k S₀).symm v, ?_⟩
    apply (GaloisPointComparison.rationalCoeffEquiv k G).injective
    change GaloisPointComparison.rationalCoeffEquiv k G
      (rationalPoints.map s ((GaloisPointComparison.rationalCoeffEquiv k S₀).symm v)) =
        GaloisPointComparison.rationalCoeffEquiv k G (rationalPoints.map j x)
    rw [GaloisPointComparison.rationalCoeffEquiv_map, GaloisPointComparison.rationalCoeffEquiv_map,
      MulEquiv.apply_symm_apply]
    exact hv
  have ht : IsSplitTorus (splitTorus (Spec R) I) := ⟨I, hI, ⟨Iso.refl _⟩⟩
  obtain ⟨f₀, hf₀⟩ := ht.exists_factor_of_kpoints s.hom.hom j.hom.hom hk
  have hr : SubgroupFunctor.range j ≤ SubgroupFunctor.range s := by
    intro U z hz
    obtain ⟨x, rfl⟩ := hz
    change U ⟶ (splitTorus (Spec R) I).X at x
    refine ⟨x ≫ f₀, ?_⟩
    change (x ≫ f₀) ≫ s.hom.hom = x ≫ j.hom.hom
    rw [Category.assoc, hf₀]
  let hsrep : (SubgroupFunctor.range s).IsRepresentedBy s := ⟨hmon, rfl⟩
  exact ⟨e.hom ≫ hsrep.factorHom j hr, by
    rw [Category.assoc, hsrep.factorHom_comp, Iso.hom_inv_id_assoc]⟩

omit [Infinite k] in
private theorem mono_of_closedSubgroup {H M : GroupScheme (Spec R)} (j : H ⟶ M)
    (hj : IsClosedSubgroup j) : Mono j := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  constructor
  intro X a c hac
  apply Grp.hom_ext
  exact (cancel_mono j.hom.hom).mp (congrArg (fun z : X ⟶ M => z.hom.hom) hac)

/-- The scalar torus is the split component of the division similitude group. -/
theorem scalarTorus_isSplitComponent (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    IsSplitComponent (scalarTorus b σ) := by
  refine ⟨⟨⟨isSplitTorus_gm, scalarTorus_isClosedSubgroup b σ⟩,
    scalarTorus_isCentral b σ⟩, ?_⟩
  intro T i hi f hf
  obtain ⟨g, hg⟩ := exists_factor_scalarTorus b σ hdiv hi.1.1 i
  have : Mono (scalarTorus b σ) := mono_of_closedSubgroup _ (scalarTorus_isClosedSubgroup b σ)
  have : Mono i := mono_of_closedSubgroup i hi.1.2
  exact ⟨⟨g, (cancel_mono (scalarTorus b σ)).mp (by simp only [Category.assoc, hg, hf,
    Category.id_comp]), (cancel_mono i).mp (by simp only [Category.assoc, hf, hg,
    Category.id_comp])⟩⟩

/-- The unitary group of the division algebra has split rank zero. -/
theorem unitaryGroupScheme_isAnisotropic (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    IsAnisotropic (unitaryGroupScheme b σ) := by
  classical
  apply isAnisotropic_iff.mpr
  intro I _ i hi
  let := Fintype.ofFinite I
  have ht : IsSplitTorus (splitTorus (Spec R) I) := ⟨I, inferInstance, ⟨Iso.refl _⟩⟩
  obtain ⟨f, hf⟩ := exists_factor_scalarTorus b σ hdiv ht (i ≫ unitaryInclusion b σ)
  let a : characterLattice (splitTorus.commGroupScheme (Spec R) I) := Additive.ofMul f
  have hsquare : (2 : ℤ) • a = 0 := by
    change CommGroupScheme.groupHom ((2 : ℤ) • a) = CommGroupScheme.groupHom
      (0 : characterLattice (splitTorus.commGroupScheme (Spec R) I))
    apply hom_ext_points
    intro U x
    rw [comp_groupHom_zsmul, comp_groupHom_zero]
    apply (Gm.pointsEquiv (Spec R) U).injective
    rw [_root_.map_zpow, _root_.map_one]
    let u := Gm.pointsEquiv (Spec R) U (x ≫ f.hom.hom)
    have he : (x ≫ f.hom.hom) ≫ (scalarTorus b σ).hom.hom =
        (x ≫ i.hom.hom) ≫ (unitaryInclusion b σ).hom.hom := by
      rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hf]
    have hu := unitaryInclusion_points b σ U (x ≫ i.hom.hom)
    rw [← he, scalarTorus_points] at hu
    have hv := congrArg (fun z => z.val.2) hu
    change 1 = u ^ (2 : ℕ) at hv
    exact_mod_cast hv.symm
  have ha : a = 0 := by
    apply (splitTorus.characterLatticeEquiv k I).injective
    have h := congrArg (splitTorus.characterLatticeEquiv k I) hsquare
    rw [_root_.map_zsmul, _root_.map_zero] at h
    rw [_root_.map_zero]
    funext j
    have hj := congrFun h j
    change (2 : ℤ) * splitTorus.characterLatticeEquiv k I a j = 0 at hj
    exact (mul_eq_zero.mp hj).resolve_left (by decide)
  have hf0 : f = 0 := congrArg CommGroupScheme.groupHom ha
  have : Mono (unitaryInclusion b σ) := mono_of_closedSubgroup _
    (unitaryInclusion_isClosedImmersion b σ)
  have hi0 : i = 0 := (cancel_mono (unitaryInclusion b σ)).mp (by
    rw [← hf, hf0, Limits.zero_comp, Limits.zero_comp])
  have hi' : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  constructor
  intro j
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hz1 : z ≠ 1 := fun h => hz (by simp [h])
  let t : I → kˣ := fun _ => Units.mk0 z hz0
  let e := @splitTorus.algebraPointsEquiv R I _ k _ _
  have hxy : e.symm t = e.symm 1 := (cancel_mono i.hom.hom).mp (by
    rw [hi0, CentralRigidity.zero_hom_hom, MonObj.comp_one, MonObj.comp_one])
  exact hz1 (congrArg (fun v : I → kˣ => (v j : k)) (e.symm.injective hxy))

end Langlands.Shimura.AlgebraInvolution.SchemeModel
