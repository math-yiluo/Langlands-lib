import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Integral models of fixed points of a finite cyclic action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private theorem isFixedPointRepresentation_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S)
    {H C : GroupScheme S} {H' : GroupScheme S'} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {θ' : Θ →* Aut H'} {i : C ⟶ H}
    (hi : IsFixedPointRepresentation θ i) (e : (GroupScheme.baseChange b).obj H ≅ H')
    (he : ∀ t, (GroupScheme.baseChange b).map (θ t).asIso.hom ≫ e.hom =
      e.hom ≫ (θ' t).asIso.hom) :
    IsFixedPointRepresentation θ' ((GroupScheme.baseChange b).map i ≫ e.hom) := by
  let B := GroupScheme.baseChange b
  let : Mono i.hom.hom := hi.1
  let : Mono (B.map i).hom.hom := by
    change Mono ((Over.pullback b).map i.hom.hom)
    infer_instance
  let e' : (B.obj H).X ≅ H'.X := (Grp.forget (Over S')).mapIso e
  let : IsIso e'.hom := e'.isIso_hom
  have hehom : e'.hom = e.hom.hom.hom := rfl
  refine ⟨?_, fun T y => ?_⟩
  · rw [Grp.comp_hom_hom, ← hehom]
    exact mono_comp _ _
  let y' := y ≫ e'.inv
  have hy : y' ≫ e'.hom = y := by
    change (y ≫ e'.inv) ≫ e'.hom = y
    rw [Category.assoc, e'.inv_hom_id, Category.comp_id]
  have hfactor :
      (∃ z, z ≫ (B.map i ≫ e.hom).hom.hom = y) ↔
        ∃ z, z ≫ (B.map i).hom.hom = y' := by
    simp only [Grp.comp_hom_hom, ← hehom]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (cancel_mono e'.hom).mp ((Category.assoc _ _ _).trans (hz.trans hy.symm))⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (Category.assoc _ _ _).symm.trans
        ((congrArg (fun w => w ≫ e'.hom) hz).trans hy)⟩
  rw [hfactor, ← SubgroupFunctor.mem_range, SubgroupFunctor.range_baseChangeHom,
    SubgroupFunctor.mem_baseChange, SubgroupFunctor.mem_range, hi.2]
  apply forall_congr'
  intro t
  have hcomp :
      y' ≫ (B.map (θ t).asIso.hom).hom.hom ≫ e'.hom =
        y ≫ (θ' t).asIso.hom.hom.hom := by
    have ht := congrArg (fun f : B.obj H ⟶ H' => f.hom.hom) (he t)
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← hehom] at ht
    rw [ht, ← Category.assoc, hy]
  rw [← baseChangePointsEquiv_comp, (baseChangePointsEquiv b H T).apply_eq_iff_eq,
    ← cancel_mono e'.hom, Category.assoc, hcomp, hy]

private theorem exists_integralAction
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} {Θ : Type u} [Group Θ]
    (M : IntegralModel R K H) (hM : M.IsSmooth)
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := K)) (θ : Θ →* Aut H)
    (hstable : ∀ t, ∀ g ∈ M.integralPoints,
      rationalPoints.map (θ t).asIso.hom g ∈ M.integralPoints) :
    ∃ θM : Θ →* Aut M.group, ∀ t,
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (θM t).asIso.hom ≫
        M.genericIso.hom = M.genericIso.hom ≫ (θ t).asIso.hom := by
  let φ (t : Θ) : M.Hom M (θ t).asIso.hom :=
    Classical.choice (hext H H _ M M hM (hstable t))
  let ψ (t : Θ) : M.Hom M (θ t).asIso.inv := by
    rw [← Iso.symm_hom, ← Aut.inv_asIso, ← map_inv]
    exact φ t⁻¹
  let e (t : Θ) : M.Iso M (θ t).asIso := IntegralModel.Iso.ofHoms (φ t) (ψ t)
  let θM : Θ →* Aut M.group :=
    { toFun := fun t => Aut.of (e t).iso
      map_one' := by
        apply Aut.ext
        apply Iso.ext
        change (e 1).iso.hom = 𝟙 M.group
        apply IntegralModel.hom_eq_of_generic (M := M) (N := M)
        apply (cancel_mono M.genericIso.hom).mp
        rw [CategoryTheory.Functor.map_id (GroupScheme.baseChange (Spec.algebraMap R K)),
          Category.id_comp, (e 1).generic_comm, map_one,
          Aut.one_asIso, Iso.refl_hom, Category.comp_id]
      map_mul' := by
        intro s t
        apply Aut.ext
        apply Iso.ext
        change (e (s * t)).iso.hom = (e t).iso.hom ≫ (e s).iso.hom
        apply IntegralModel.hom_eq_of_generic (M := M) (N := M)
        apply (cancel_mono M.genericIso.hom).mp
        rw [(e (s * t)).generic_comm, map_mul, Aut.mul_asIso, Iso.trans_hom,
          Functor.map_comp, Category.assoc, (e s).generic_comm]
        simp only [← Category.assoc, (e t).generic_comm] }
  exact ⟨θM, fun t => (e t).generic_comm⟩

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  {Θ : Type u} [Group Θ] [Finite Θ] [IsCyclic Θ]

local notation "R" => fixedFieldIntegers F
local notation "K" => UnramifiedClosure F
local notation "B" => GroupScheme.baseChange (Spec.algebraMap R K)

/-- Fixed-point descent on generic points and the existence of a smooth ambient
model give the fixed-point model clause over the maximal unramified integers. -/
def StableSubgroupFixedModelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    (Θ : Type u) [Group Θ] [Finite Θ] [IsCyclic Θ],
    ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (c : G ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (P : Subgroup (rationalPoints G)) (Y : Subgroup (rationalPoints H)),
      IsFixedPointDescent F θ c P Y →
      (∃ M : IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) H,
        M.IsSmooth ∧ M.integralPoints = Y) →
      HasFixedPointModel F θ c P Y

private theorem stableSubgroupFixedModel_aux
    (hn : ¬ ringChar 𝓀[F] ∣ Nat.card Θ)
    {θ : Θ →* Aut H} {c : G ⟶ H} (hc : IsFixedPointRepresentation θ c)
    {P : Subgroup (rationalPoints G)} {Y : Subgroup (rationalPoints H)}
    (hdescent : IsFixedPointDescent F θ c P Y)
    (hex : ∃ M : IntegralModel R K H, M.IsSmooth ∧ M.integralPoints = Y) :
    HasFixedPointModel F θ c P Y := by
  let : IsDiscreteValuationRing R := (separableUnramifiedArithmetic F).2.2.2.1
  let : Fintype Θ := Fintype.ofFinite Θ
  have hnR : IsUnit (Fintype.card Θ : R) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    intro hzero
    apply hn
    rw [Nat.card_eq_fintype_card, ← CharP.cast_eq_zero_iff (𝓀[F]) (ringChar 𝓀[F])]
    apply (residueToFixedField F).injective
    rw [map_natCast, map_zero, hzero]
  refine ⟨hex, fun M hM hY => ?_⟩
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  obtain ⟨θM, hθM⟩ := exists_integralAction M hM hext θ (fun t g hg => by
    rw [hY] at hg ⊢
    rw [← hdescent.stable t]
    exact Subgroup.mem_map_of_mem _ hg)
  let : Smooth M.group.X.hom := hM
  obtain ⟨C, i, hi, hcl, hsm⟩ :=
    cyclicFixedSubgroupSmooth (CommRingCat.of R) M.group Θ hnR θM
  let : Smooth C.X.hom := hsm
  let : IsClosedImmersion i.hom.hom.left := hcl
  let : IsAffineHom C.X.hom := by
    have h : IsAffineHom (i.hom.hom.left ≫ M.group.X.hom) := inferInstance
    simpa only [Over.w] using h
  have hiK := isFixedPointRepresentation_baseChange (Spec.algebraMap R K)
    hi M.genericIso hθM
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := Θ)
  let hrep := (isFixedPointRepresentation_iff_endomorphismFixed θ _ hs).mp hiK
  let hrepG := (isFixedPointRepresentation_iff_endomorphismFixed θ c hs).mp hc
  let N : IntegralModel R K G :=
    { group := C
      genericIso := hrep.isoOfIsRepresentedBy hrepG }
  let m : N.Hom M c :=
    { hom := i
      generic_comm := (hrep.isoOfIsRepresentedBy_hom_comp hrepG).symm }
  refine ⟨θM, hθM, N, m, hsm, ?_, hi⟩
  rw [hdescent.eq_comap, ← hY]
  let : Mono c.hom.hom := hc.1
  have hcinj : Function.Injective (rationalPoints.map c) :=
    fun _ _ h => (cancel_mono c.hom.hom).mp h
  ext g
  constructor
  · exact m.map_mem_integralPoints
  · rintro ⟨x, hx⟩
    have hxfix (t : Θ) : x ≫ (θM t).asIso.hom.hom.hom = x := by
      apply M.integralPointMap_injective
      let φ : M.Hom M (θ t).asIso.hom := ⟨_, hθM t⟩
      change M.integralPointMap (rationalPoints.map φ.hom x) = _
      rw [φ.integralPointMap_naturality, hx]
      exact (hc.2 _ _).mp ⟨g, rfl⟩ t
    obtain ⟨y, hy⟩ := (hi.2 _ _).mpr hxfix
    refine ⟨y, hcinj ?_⟩
    rw [← m.integralPointMap_naturality]
    change M.integralPointMap (y ≫ i.hom.hom) = _
    rw [hy, hx]

theorem stableSubgroupFixedModel : StableSubgroupFixedModelStatement.{u} := by
  intro F _ _ _ _ G H Θ _ _ _ hn θ c hc P Y hdescent hex
  exact stableSubgroupFixedModel_aux hn hc hdescent hex

end MaximalUnramified

end Langlands.Geometry.Building
