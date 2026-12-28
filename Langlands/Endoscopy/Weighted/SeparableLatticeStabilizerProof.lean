import Langlands.Endoscopy.Weighted.SeparableLatticeStabilizer
import Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral
import Langlands.GroupScheme.IntegralModel.CoefficientTower
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.IntegralModel.OfReductive
import Langlands.GroupScheme.Rational.RingEquivBaseChange
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Geometry.AlgebraicPointFiniteDescent
import Langlands.GroupScheme.IntegralModel.ReductiveModelFibre
import Langlands.LocalField.FiniteExtension
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Descent of the Lie lattice stabilizer test to finite extensions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8000

namespace SeparableStabilizer

section Transport
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {M : IntegralModel R K G} {N : IntegralModel R K H}

/-- The two conditions on a generic point, expressed without choosing a valuation. -/
private def Preserves (M : IntegralModel R K G) (g : rationalPoints G) : Prop :=
  (∀ χ : rationalCharacters G, (rationalCharacterEval χ g : K) ∈ Set.range (algebraMap R K)) ∧
  ∀ X, GenericLie.adjoint R g X ∈ M.lieLattice ↔ X ∈ M.lieLattice

private theorem map_lattice_iff {f : G ≅ H} (e : M.Iso N f) (X : GenericLie R G) :
    GenericLie.map R f.hom X ∈ N.lieLattice ↔ X ∈ M.lieLattice := by
  have d : N.Hom M f.inv := by
    refine ⟨e.iso.inv, ?_⟩
    rw [← cancel_mono f.hom, Category.assoc, Category.assoc, ← e.generic_comm,
      ← Category.assoc, ← Functor.map_comp, e.iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, f.inv_hom_id, Category.comp_id]
  have he : GenericLie.map R f.inv (GenericLie.map R f.hom X) = X := by
    apply (GenericLie.equiv R G).injective
    simp only [GenericLie.map_apply, LinearEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [lieKernelHomLinear_val, lieKernelHomLinear_val, Category.assoc, ← Grp.comp_hom_hom,
      f.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  exact ⟨fun h => d.map_lieLattice_le ⟨_, h, he⟩,
    fun h => e.toHom.map_lieLattice_le ⟨_, h, rfl⟩⟩

private theorem preserves_of_iso {f : G ≅ H} (e : M.Iso N f) {g : rationalPoints G}
    (h : Preserves N (rationalPoints.map f.hom g)) : Preserves M g := by
  constructor
  · intro χ
    have hh := h.1 (characterRestrict f.inv χ)
    rw [GroupScheme.rationalCharacterEval_characterRestrict] at hh
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      f.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using hh
  · intro X
    have he : GenericLie.map R f.hom (GenericLie.adjoint R g X) =
        GenericLie.adjoint R (rationalPoints.map f.hom g) (GenericLie.map R f.hom X) := by
      simp only [GenericLie.map_apply, GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply,
        AffineWeil.sectionsCoeffEquiv_target, lieKernelHomLinear_adjoint]
    rw [← map_lattice_iff e, he, h.2, map_lattice_iff e]

variable (A L : Type u) [CommRing A] [IsDomain A] [Field L] [Algebra R A] [Algebra A L]
    [IsFractionRing A L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]

omit [IsDomain R] [IsFractionRing R K] [IsDomain A] [Algebra R A] [IsFractionRing A L]
  [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L] in
private theorem extend_adjoint (g : rationalPoints G) (X : GenericLie R G) :
    GenericLie.baseChangeMap R A L G (GenericLie.adjoint R g X) =
      GenericLie.adjoint A (rationalExtend K L G g) (GenericLie.baseChangeMap R A L G X) := by
  have h : Lie.affineBaseChangeEquiv K L G L
      (AffineWeil.sectionsCoeffEquiv L _ (rationalExtend K L G g)) =
      Lie.affineMap G (Algebra.ofId K L) (AffineWeil.sectionsCoeffEquiv K G g) := by
    have he (q : Lie.AffinePoints (baseChanged K L G) L) :
        Lie.affineBaseChangeEquiv K L G L q = (affinePointsBaseChangeMulEquiv K L L G).symm q := by
      apply Over.OverMorphism.ext
      rw [Lie.affineBaseChangeEquiv_left, affinePointsBaseChangeMulEquiv_symm_left]
    rw [he, rationalExtend_hom_eq_baseChangeSectionHom,
      AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom, MulEquiv.symm_apply_apply]
    rfl
  let e := Lie.kernelBaseChangeLinearEquiv K L G L
  apply (GenericLie.equiv A _).injective
  change e.symm (lieKernelMapLinear G (Algebra.ofId K L)
    (adjoint G K (AffineWeil.sectionsCoeffEquiv K G g) (GenericLie.equiv R G X))) =
    adjoint _ L (AffineWeil.sectionsCoeffEquiv L _ (rationalExtend K L G g))
      (e.symm (lieKernelMapLinear G (Algebra.ofId K L) (GenericLie.equiv R G X)))
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
      h, LinearEquiv.apply_symm_apply, adjoint_naturality]

private theorem preserves_of_extension
    (hi : ∀ x : K, algebraMap K L x ∈ Set.range (algebraMap A L) →
      x ∈ Set.range (algebraMap R K)) (g : rationalPoints G)
    (h : Preserves (M.baseChange A L) (rationalExtend K L G g)) : Preserves M g := by
  constructor
  · intro χ
    have hh := h.1 (rationalCharacters.baseChange (baseMap K L) χ)
    rw [rationalCharacterEval_extend] at hh
    exact hi _ hh
  · intro X
    rw [← M.baseChangeMap_mem_lieLattice_iff A L hi, extend_adjoint, h.2,
      M.baseChangeMap_mem_lieLattice_iff A L hi]

end Transport

open Geometry.Building

section Finite

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {G : GroupScheme (Spec (CommRingCat.of E))}
  [IsAffineHom G.X.hom]

private theorem integral_of_preserves (M : IntegralModel ↥𝒪[E] E G)
    (hr : IsReductive M.group) (s : rationalPoints G) (h : Preserves M s) :
    s ∈ M.integralPoints := by
  have hG := isConnectedReductive_of_isReductive_model M hr
  refine (RationalLie.mem_integralPoints_iff hG M
    (hr.isConnectedReductive_algebraMap 𝓀[E]) hr.smooth s).2 ⟨?_, fun X => h.2 X⟩
  rw [RationalLie.valuationHeight_eq_zero_iff, mem_characterValuationKernel]
  intro χ
  have hle (ψ : rationalCharacters G) :=
    (normalizedMultiplicativeValuation_le_one_iff _).2 (h.1 ψ)
  refine le_antisymm (hle χ) ?_
  have he := rationalCharacterEval_add χ (-χ) s
  rw [add_neg_cancel, rationalCharacterEval_zero] at he
  calc
    1 = FML.normalizedMultiplicativeValuation E (rationalCharacterEval χ s : E) *
        FML.normalizedMultiplicativeValuation E (rationalCharacterEval (-χ) s : E) := by
          rw [← map_mul, ← Units.val_mul, ← he, Units.val_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right' (hle (-χ))

end Finite

section Tower
variable {F L K : Type u} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
    [Algebra L K] [IsScalarTower F L K]
    {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem tower_point (x : rationalPoints (baseChanged F L G))
    (s : rationalPoints (baseChanged F K G))
    (h : baseMap L K ≫ (baseChangeCoeffEquiv F L G x).left =
      (baseChangeCoeffEquiv F K G s).left) :
    rationalPoints.map (IntegralModel.coefficientTowerGenericIso
      (K := F) (L := L) (P := K) (G := G)).hom
      (rationalExtend L K (baseChanged F L G) x) = s := by
  apply (baseChangeCoeffEquiv F K G).injective
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, rationalPoints.map_apply, Over.comp_left,
    Category.assoc, IntegralModel.coefficientTowerGenericIso, Descent.pullbackComparison_hom_fst,
    ← Category.assoc, rationalExtend_fst, Category.assoc, ← baseChangeCoeffEquiv_left]
  exact h

end Tower

section Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F

local instance integerAlgebra : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := sepClosureValuation F)
local instance integerTower : IsScalarTower ↥𝒪[F] O K :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem integral_over_closure {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G) (hr : IsReductive M.group)
    (s : rationalPoints (baseChanged F K G)) (h : Preserves (M.baseChange O K) s) :
    s ∈ (M.baseChange O K).integralPoints := by
  have : Smooth G.X.hom := smooth_of_isReductive_model M hr
  obtain ⟨L, fL, aL, fin, i, t, ht, ht'⟩ := Geometry.exists_finite_field_point_descent
    G.X.hom (baseChangeCoeffEquiv F K G s).left (baseChangeCoeffEquiv F K G s).w
  let : Algebra L K := i.toRingHom.toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let x := (baseChangeCoeffEquiv F L G).symm (Over.homMk t ht')
  have hx := tower_point x s (by rw [show baseChangeCoeffEquiv F L G x = Over.homMk t ht' from
    MulEquiv.apply_symm_apply _ _]; exact ht)
  let := LocalField.FiniteExtension.normedField F L
  let := LocalField.FiniteExtension.valuativeRel F L
  let := LocalField.FiniteExtension.isLocalField F L
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    refine ⟨fun a b => ?_⟩
    change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
      ValuativeRel.valuation L (algebraMap F L a) ≤ ValuativeRel.valuation L (algebraMap F L b)
    simp only [← Valuation.Compatible.vle_iff_le]
    exact (LocalField.FiniteExtension.algebraMap_vle_iff F L a b).symm
  let : (ValuativeRel.valuation L).HasExtension (sepClosureValuation F) := by
    refine ⟨fun a b => ?_⟩
    change ValuativeRel.valuation L a ≤ ValuativeRel.valuation L b ↔
      sepClosureValuation F (i a) ≤ sepClosureValuation F (i b)
    rw [← Valuation.Compatible.vle_iff_le]
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
    let : CompleteSpace F := LocalGalois.localNormedField_complete F
    change _ ↔ LocalGalois.spectralValuation F K (i a) ≤ LocalGalois.spectralValuation F K (i b)
    rw [LocalField.spectralValuation_algHom F L K, LocalField.spectralValuation_algHom F L K]
    rfl
  let : Algebra ↥𝒪[F] ↥𝒪[L] := Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := ValuativeRel.valuation L)
  let : Algebra ↥𝒪[L] O := Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation L) (vA := sepClosureValuation F)
  have : IsScalarTower ↥𝒪[F] ↥𝒪[L] L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ↥𝒪[L] O K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ↥𝒪[F] ↥𝒪[L] O := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact Subtype.ext (i.commutes (a : F)).symm
  have hi (z : L) (hz : algebraMap L K z ∈ Set.range (algebraMap O K)) :
      z ∈ Set.range (algebraMap ↥𝒪[L] L) := by
    obtain ⟨b, hb⟩ := hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    apply (Valuation.HasExtension.val_map_le_one_iff (vR := ValuativeRel.valuation L)
      (vA := sepClosureValuation F) z).mp
    rw [← hb]
    exact b.property
  let e := M.baseChangeTowerIso (A := ↥𝒪[L]) (L := L) (B := O) (P := K)
  have h' := preserves_of_iso e (g := rationalExtend L K (baseChanged F L G) x)
    (hx.symm ▸ h)
  have hx' := preserves_of_extension (M := M.baseChange ↥𝒪[L] L) O K hi x h'
  have hxint := integral_of_preserves (M.baseChange ↥𝒪[L] L)
    (hr.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[L])) x hx'
  rw [← hx]
  apply e.toHom.map_mem_integralPoints
  rw [rationalExtend_hom_eq_baseChangeSectionHom]
  exact (M.baseChange ↥𝒪[L] L).baseChange_map_mem_integralPoints O K hxint

end Separable

end SeparableStabilizer

open SeparableStabilizer

/-- The character and adjoint tests detect integral points after passage to
    the separable closure, for groups with reductive integral descent. -/
theorem separableLatticeStabilizer : SeparableLatticeStabilizerStatement.{u} := by
  intro F _ _ _ _ G _ M hd s
  let K := SeparableClosure F
  let O := sepClosureIntegers F
  constructor
  · intro hs
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    have hker := M.integralPoints_le_characterValuationKernel (v := sepClosureValuation F)
      (fun r => r.property) hs
    refine ⟨fun χ => (Geometry.Building.mem_characterValuationKernel.mp hker χ).le, ?_⟩
    intro X
    refine ⟨fun h => ?_, M.adjoint_mem_lieLattice hs⟩
    have h' := M.adjoint_mem_lieLattice (M.integralPoints.inv_mem hs) h
    rwa [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one] at h'
  · rintro ⟨hc, hl⟩
    obtain ⟨H, hr, ⟨e⟩⟩ := hd
    let N := IntegralModel.ofReductive (K := F) H hr
    let : IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj H).X.hom :=
      N.generic_isAffineHom
    let : Algebra ↥𝒪[F] O := integerAlgebra
    have : IsScalarTower ↥𝒪[F] O K := IsScalarTower.of_algebraMap_eq' rfl
    let P := N.baseChange O K
    let f := P.genericIso.symm ≪≫ (GroupScheme.baseChange (Spec.algebraMap O K)).mapIso e ≪≫
      M.genericIso
    let a : P.Iso M f := ⟨e, by simp [f]⟩
    let y := rationalPoints.map f.inv s
    have hy : rationalPoints.map f.hom y = s := by
      simp only [y, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        f.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    have hh : Preserves M s := ⟨fun χ => ⟨⟨_, hc χ⟩, rfl⟩, hl⟩
    have hy' := preserves_of_iso a (g := y) (hy.symm ▸ hh)
    rw [← hy]
    exact a.toHom.map_mem_integralPoints (integral_over_closure N hr y hy')

end Langlands.Endoscopy.Weighted
