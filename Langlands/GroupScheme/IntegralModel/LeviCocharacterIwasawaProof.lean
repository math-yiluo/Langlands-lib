import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa
import Langlands.GroupScheme.IntegralModel.LeviMaximalCocharacter
import Langlands.GroupScheme.IntegralModel.DynamicLimitIntegrality
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof
import Langlands.GroupScheme.Torus.FibreSpreadingProof
import Langlands.GroupScheme.Torus.Locality
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Dynamic.LimitMap
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Rational.GenericCentralizerReduction
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Reductive.GenericFiberGeometry

/-! # Iwasawa decomposition along a central cocharacter of a Levi subgroup: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

namespace Langlands.GroupScheme.IntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Reductive

variable {G : GroupScheme (Spec (CommRingCat.of F))} (𝒢 : IntegralModel ↥𝒪[F] F G)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The generic group of a model whose group scheme is reductive is connected reductive. -/
theorem isConnectedReductive_generic_of_isReductive (h : IsReductive 𝒢.group) :
    IsConnectedReductive G :=
  (fieldReductive_of_residueReductive 𝒢.group Set.univ
    (fun t _ => h.isConnectedReductive_residueFiber t) (Spec.algebraMap ↥𝒪[F] F)
    (Set.mem_univ _)).of_iso 𝒢.genericIso.symm

/-- The special fibre of a model whose group scheme is reductive is connected reductive. -/
theorem isConnectedReductive_special_of_isReductive (h : IsReductive 𝒢.group) :
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj 𝒢.group) :=
  fieldReductive_of_residueReductive 𝒢.group Set.univ
    (fun t _ => h.isConnectedReductive_residueFiber t) (Spec.algebraMap ↥𝒪[F] 𝓀[F])
    (Set.mem_univ _)

end Reductive

section Torus

variable {H : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))}

/-- If the special fibre over `𝓀[F]` is a torus, so is the fibre over the residue field of the
closed point of `Spec 𝒪[F]`. -/
theorem isTorus_closedFibre_of_isTorus_special
    (hT : IsTorus ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj H)) :
    IsTorus (RelativeIdentityComponent.residueFiber H (IsLocalRing.closedPoint ↥𝒪[F])) := by
  let S : Scheme.{u} := Spec (CommRingCat.of ↥𝒪[F])
  let s : S := IsLocalRing.closedPoint ↥𝒪[F]
  let f₀ : Spec (S.residueField s) ⟶ S := S.fromSpecResidueField s
  let e := Langlands.AlgebraicGeometry.closedPointResidueSpecIso ↥𝒪[F]
  let φ : S.residueField s ⟶ CommRingCat.of 𝓀[F] := Spec.preimage e.hom
  have hφ : Spec.map φ = e.hom := Spec.map_preimage _
  have hc : Spec.map φ ≫ f₀ = Spec.algebraMap ↥𝒪[F] 𝓀[F] := by
    rw [hφ]
    exact Langlands.AlgebraicGeometry.closedPointResidueSpecIso_hom_fromSpecResidueField _
  refine @IsTorus.of_baseChange ↥(S.residueField s) 𝓀[F] _ _ φ.hom.toAlgebra
    (RelativeIdentityComponent.residueFiber H s) ?_
  exact IsTorus.of_iso ((baseChangeCompIso f₀ (Spec.map φ) H).symm ≪≫
    eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj H) hc)) hT

/-- A reductive group scheme over `𝒪[F]` whose fibre at the closed point is a torus is a torus
over `𝒪[F]`. -/
theorem isRelativeTorus_of_isTorus_closedFibre (hH : IsReductive H)
    (hT : IsTorus (RelativeIdentityComponent.residueFiber H (IsLocalRing.closedPoint ↥𝒪[F]))) :
    RelativeTorus.IsTorus H := by
  have := hH.smooth
  have := hH.isAffineHom
  obtain ⟨U, hU, hUT⟩ := torusFibreSpreading _ H
    (fun s => (hH.isConnectedReductive_residueFiber s).connectedSpace) _ hT
  have hall : ∀ s, s ∈ U := fun s =>
    (IsLocalRing.specializes_closedPoint s).mem_open U.isOpen hU
  let 𝒰 : (Spec (CommRingCat.of ↥𝒪[F])).OpenCover :=
    Scheme.Cover.mkOfCovers PUnit (fun _ => U.toScheme) (fun _ => U.ι)
      (fun s => ⟨PUnit.unit, ⟨s, hall s⟩, rfl⟩)
  exact RelativeTorus.IsTorus.of_openCover 𝒰 (fun _ => hUT)

end Torus

section Extension

variable {M : GroupScheme (Spec (CommRingCat.of F))} (ℳ : IntegralModel ↥𝒪[F] F M)

/-- A central cocharacter of the generic group of a reductive model extends to a cocharacter of
the model. -/
theorem exists_genericCocharacter_eq_of_central (hℳ : IsReductive ℳ.group)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M)
    (hν : ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ M.X),
      x ∈ (Dynamic.centralizer ν).carrier T) :
    ∃ ν₀ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ ℳ.group, ℳ.genericCocharacter ν₀ = ν := by
  have hM := ℳ.isConnectedReductive_generic_of_isReductive hℳ
  have hMs := ℳ.isConnectedReductive_special_of_isReductive hℳ
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : Smooth ℳ.group.X.hom := hℳ.smooth
  obtain ⟨χ₀, hχ₀⟩ := ℳ.exists_cocharacter_isTorus_specialCentralizer hM hMs
  let j := Dynamic.Affine.centralizerHom (ℳ.genericCocharacter χ₀)
  have hj : IsClosedSubgroup j := Dynamic.Affine.isClosedSubgroup_centralizerHom _
  have hjχ := ℳ.range_centralizerHom_genericCocharacter χ₀
  let Z := DynamicCentralizer.model ℳ χ₀ j hj hjχ
  have hL : IsConnectedReductive
      (Dynamic.Affine.centralizerScheme (ℳ.genericCocharacter χ₀)) :=
    dynamicCentralizerReductive F M hM _ _ _ hj
      (Dynamic.Affine.isRepresentedBy_centralizerHom _)
  have hZs : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj Z.group) :=
    hχ₀.isConnectedReductive_of_fieldSplitting
  have hZ : IsReductive Z.group := Z.isReductive_of_reductive_localField hL hZs
  have hZT : RelativeTorus.IsTorus Z.group :=
    isRelativeTorus_of_isTorus_closedFibre hZ (isTorus_closedFibre_of_isTorus_special hχ₀)
  have hrange : SubgroupFunctor.range ν ≤ Dynamic.centralizer (ℳ.genericCocharacter χ₀) :=
    Dynamic.range_le_centralizer_symm _ _ fun T x _ => hν T x
  obtain ⟨ν', hν'⟩ :=
    (Dynamic.Affine.isRepresentedBy_centralizerHom (ℳ.genericCocharacter χ₀)).exists_comp_eq
      ν hrange
  obtain ⟨χ₁, hχ₁⟩ := torusModelCocharacter F _ Z hZT ν'
  refine ⟨χ₁ ≫ (DynamicCentralizer.inclusion ℳ χ₀ j hj hjχ).hom, ?_⟩
  have hc : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map
        (DynamicCentralizer.inclusion ℳ χ₀ j hj hjχ).hom ≫ ℳ.genericIso.hom =
      Z.genericIso.hom ≫ j :=
    (DynamicCentralizer.inclusion ℳ χ₀ j hj hjχ).generic_comm
  rw [← hν', ← hχ₁, Category.assoc, ← hc, genericCocharacter, Dynamic.baseChangeCocharacter,
    Dynamic.baseChangeCocharacter, Functor.map_comp]
  simp only [Category.assoc]

end Extension

/-- **Iwasawa decomposition along a central cocharacter of a Levi subgroup.** -/
theorem leviCocharacterIwasawa : LeviCocharacterIwasawaStatement.{u} := by
  intro F _ _ _ _ G M 𝒢 ℳ m h𝒢 hℳ ⟨φ⟩ hK ν hm
  have hG := 𝒢.isConnectedReductive_generic_of_isReductive h𝒢
  have hGs := 𝒢.isConnectedReductive_special_of_isReductive h𝒢
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Mono m.hom.hom := hm.1
  -- Every point of `M` centralizes `ν`.
  have hcent : ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ M.X),
      x ∈ (Dynamic.centralizer ν).carrier T := by
    intro T x
    rw [Dynamic.centralizer_eq_comap_of_mono ν m, SubgroupFunctor.mem_comap, ← hm.2]
    exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
  obtain ⟨ν₀, hν₀⟩ := ℳ.exists_genericCocharacter_eq_of_central hℳ ν hcent
  let χ := ν₀ ≫ φ.hom
  have hχ : 𝒢.genericCocharacter χ = ν ≫ m := by
    rw [← hν₀]
    simp only [χ, genericCocharacter, Dynamic.baseChangeCocharacter]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [φ.generic_comm]
  refine ⟨fun g => ?_, fun u hu x hux => ?_⟩
  · -- Iwasawa covering by `P_G(ν)(F)`, then the Levi decomposition of the parabolic factor.
    have hg : g ∈ Set.range (rationalPoints.map (𝒢.cellParabolicHom χ)) *
        (𝒢.integralPoints : Set (rationalPoints G)) := by
      rw [𝒢.cellIwasawa χ hG hGs]
      trivial
    obtain ⟨_, ⟨p, rfl⟩, k, hk, hpk⟩ := hg
    have hq : rationalPoints.map (𝒢.cellParabolicHom χ) p ∈
        (Dynamic.parabolic (ν ≫ m)).carrier (Over.mk (𝟙 _)) := by
      rw [← hχ, ← (𝒢.isRepresentedBy_cellParabolicHom χ).2]
      exact SubgroupFunctor.mem_range.2 ⟨p, rfl⟩
    have hl := Dynamic.limit_mem_centralizer (ν ≫ m) ⟨_, hq⟩
    rw [← hm.2] at hl
    obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.1 hl
    refine ⟨x, _, Dynamic.mul_inv_limit_mem_unipotent (ν ≫ m) ⟨_, hq⟩, k, hk, ?_⟩
    have hmx : rationalPoints.map m x = Dynamic.limit (ν ≫ m) ⟨_, hq⟩ :=
      (rationalPoints.map_apply m x).trans hx
    rw [hmx, inv_mul_cancel_right]
    exact hpk.symm
  · -- The Levi factor of an integral point of `P_G(ν)(F)` is integral.
    rw [← hK]
    change rationalPoints.map m x ∈ 𝒢.integralPoints
    have hy : rationalPoints.map m x ∈ (Dynamic.centralizer (ν ≫ m)).carrier (Over.mk (𝟙 _)) := by
      rw [← hm.2]
      exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
    have hχ' : Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ 𝒢.genericIso.hom =
        ν ≫ m := hχ
    exact 𝒢.mem_integralPoints_of_unipotent_mul χ (by rw [hχ']; exact hu)
      (by rw [hχ']; exact hy) hux

end Langlands.GroupScheme.IntegralModel
