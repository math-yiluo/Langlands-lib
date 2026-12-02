import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelTowerAdmissible
import Mathlib.Data.Fintype.Order

/-! # Hecke operators at a common refinement of small CM levels -/

noncomputable section

open CategoryTheory Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  {R : Type} [CommRing R] {Γ : Type} [Monoid Γ]

local notation "small" => σ.LevelSufficientlySmall
local notation "Gf" => σ.FiniteAdelicPoints
local notation "ordinary(" U ")" => inverseOpposite (U).obj

variable (F : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ) (hF : IsLevelTrivial F)

local notation "F₀" => F ⋙ Action.forget (ModuleCat.{0} R) Γ
local notation "π" => (towerAction F hF).V.obj.ρ

/-- The operator `[K g L]` on level cohomology, transported along the fixed-vector
comparisons, with `K` and `L` the ordinary levels of `U` and `V`. -/
def levelHeckeOperator (h : TowerFixedVectorComparison F)
    (U V : σ.SmallLevelCategory) (g : Gf) :
    (F.obj (op V)).V →ₗ[R] (F.obj (op U)).V :=
  (towerFixedLegEquiv F hF h U).symm.toLinearMap.comp
    ((heckeOperator (π) (ordinary(U)) (ordinary(V)) g).comp
      (towerFixedLegEquiv F hF h V).toLinearMap)

theorem towerFixedLegEquiv_levelHeckeOperator (h : TowerFixedVectorComparison F)
    (U V : σ.SmallLevelCategory) (g : Gf) (x : (F.obj (op V)).V) :
    towerFixedLegEquiv F hF h U (levelHeckeOperator F hF h U V g x) =
      heckeOperator (π) (ordinary(U)) (ordinary(V)) g (towerFixedLegEquiv F hF h V x) :=
  (towerFixedLegEquiv F hF h U).apply_symm_apply _

variable {U V W : σ.SmallLevelCategory}

/-- The conjugate small level of a term in the double-coset operator, using the representative
`q.out * g` in the ordinary group. -/
abbrev doubleCosetTranslateLevel (g : Gf) (q : HeckeCosets (ordinary(U)) (ordinary(V)) g) :
    σ.SmallLevelCategory :=
  restrictedConj small (MulOpposite.op (((q.out : Gf) * g)⁻¹)) V

/-- The transporter with ordinary element `q.out * g`, from a refinement of the conjugate level
to the source level of the double-coset operator. -/
def doubleCosetTransporter (g : Gf) (q : HeckeCosets (ordinary(U)) (ordinary(V)) g)
    (hq : W.obj.subgroup ≤ (doubleCosetTranslateLevel g q).obj.subgroup) : W ⟶ V :=
  restrictedHom small hq ≫ restrictedConjArrow small (MulOpposite.op (((q.out : Gf) * g)⁻¹)) V

/-- There is a small common refinement of the output level and all the conjugates used in the
double-coset operator. -/
theorem exists_doubleCosetRefinement (U V : σ.SmallLevelCategory) (g : Gf) :
    ∃ W : σ.SmallLevelCategory, W.obj.subgroup ≤ U.obj.subgroup ∧
      ∀ q : HeckeCosets (ordinary(U)) (ordinary(V)) g,
        W.obj.subgroup ≤ (doubleCosetTranslateLevel g q).obj.subgroup := by
  let : Nonempty (RestrictedOrdered small) := ⟨⟨U.obj, U.property⟩⟩
  let targets (q : HeckeCosets (ordinary(U)) (ordinary(V)) g) : RestrictedOrdered small :=
    ⟨(doubleCosetTranslateLevel g q).obj, (doubleCosetTranslateLevel g q).property⟩
  obtain ⟨M, hM⟩ := Finite.exists_ge targets
  let W := restrictedInf small M U.obj
  exact ⟨⟨W.val, W.property⟩, fun _ hx => hx.2, fun q _ hx => hM q hx.1⟩

omit [Module.Finite ℚ B] in
private theorem ι_pullbackInclusion (hWU : W.obj.subgroup ≤ U.obj.subgroup)
    (y : (F.obj (op U)).V) :
    (ι (F₀) W).hom ((F.map (restrictedHom small hWU).op).hom.hom y) =
      (ι (F₀) U).hom y :=
  congrArg (fun f => ModuleCat.Hom.hom f y) (map_restrictedHom_ι (F₀) hWU)

/-- The pullback along an inclusion is injective when the output-level leg is injective. -/
theorem pullbackInclusion_injective (h : TowerFixedVectorComparison F)
    (hWU : W.obj.subgroup ≤ U.obj.subgroup) :
    Function.Injective (F.map (restrictedHom small hWU).op).hom.hom := by
  intro x y heq
  apply (h U).1
  rw [← ι_pullbackInclusion F hWU x, ← ι_pullbackInclusion F hWU y, heq]

private theorem ι_doubleCosetTransporter (g : Gf)
    (q : HeckeCosets (ordinary(U)) (ordinary(V)) g)
    (hq : W.obj.subgroup ≤ (doubleCosetTranslateLevel g q).obj.subgroup)
    (x : (F.obj (op V)).V) :
    (ι (F₀) W).hom ((F.map (doubleCosetTransporter g q hq).op).hom.hom x) =
      (π) ((q.out : Gf) * g) ((ι (F₀) V).hom x) := by
  rw [doubleCosetTransporter, op_comp, F.map_comp]
  change (ι (F₀) W).hom ((F.map (restrictedHom small hq).op).hom.hom
    ((F.map (restrictedConjArrow small (MulOpposite.op (((q.out : Gf) * g)⁻¹)) V).op).hom.hom x)) =
    _
  rw [ι_pullbackInclusion F hq, towerAction_representation_ι_apply]

/-- Pulling a double-coset operator back to a small common refinement gives the sum of the
transporter pullbacks to that level. -/
theorem levelHeckeOperator_pullback (h : TowerFixedVectorComparison F) (g : Gf)
    (hWU : W.obj.subgroup ≤ U.obj.subgroup)
    (hW : ∀ q : HeckeCosets (ordinary(U)) (ordinary(V)) g,
      W.obj.subgroup ≤ (doubleCosetTranslateLevel g q).obj.subgroup)
    (x : (F.obj (op V)).V) :
    (F.map (restrictedHom small hWU).op).hom.hom (levelHeckeOperator F hF h U V g x) =
      ∑ q : HeckeCosets (ordinary(U)) (ordinary(V)) g,
        (F.map (doubleCosetTransporter g q (hW q)).op).hom.hom x := by
  apply (h W).1
  rw [ι_pullbackInclusion F hWU, map_sum, ← towerFixedLegEquiv_apply_coe F hF h,
    towerFixedLegEquiv_levelHeckeOperator, heckeOperator_apply_out]
  exact Finset.sum_congr rfl fun q _ => (ι_doubleCosetTransporter F hF g q (hW q) x).symm

/-- A level operator giving the double-coset sum at a common refinement is the operator
transported from the tower. -/
theorem eq_levelHeckeOperator_of_pullback (h : TowerFixedVectorComparison F) (g : Gf)
    (hWU : W.obj.subgroup ≤ U.obj.subgroup)
    (hW : ∀ q : HeckeCosets (ordinary(U)) (ordinary(V)) g,
      W.obj.subgroup ≤ (doubleCosetTranslateLevel g q).obj.subgroup)
    (T : (F.obj (op V)).V →ₗ[R] (F.obj (op U)).V)
    (hT : ∀ x, (F.map (restrictedHom small hWU).op).hom.hom (T x) =
      ∑ q : HeckeCosets (ordinary(U)) (ordinary(V)) g,
        (F.map (doubleCosetTransporter g q (hW q)).op).hom.hom x) :
    T = levelHeckeOperator F hF h U V g := by
  ext x
  exact pullbackInclusion_injective F h hWU
    ((hT x).trans (levelHeckeOperator_pullback F hF h g hWU hW x).symm)

variable {F} {Γ' : Type} [Monoid Γ']
  (F' : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ') (hF' : IsLevelTrivial F')

local notation "F₀'" => F' ⋙ Action.forget (ModuleCat.{0} R) Γ'

omit [Module.Finite ℚ B] in
private theorem natTrans_pullback (α : (F₀) ⟶ (F₀')) (b : W ⟶ V) (x : (F.obj (op V)).V) :
    (α.app (op W)).hom ((F.map b.op).hom.hom x) =
      (F'.map b.op).hom.hom ((α.app (op V)).hom x) :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (α.naturality b.op)

/-- A comparison natural under all transporters commutes with the double-coset operators on the
actual level modules. The commuting actions on the two presheaves may be different. -/
theorem levelHeckeOperator_natural (α : (F₀) ⟶ (F₀'))
    (h : TowerFixedVectorComparison F) (h' : TowerFixedVectorComparison F')
    (U V : σ.SmallLevelCategory) (g : Gf) (x : (F.obj (op V)).V) :
    (α.app (op U)).hom (levelHeckeOperator F hF h U V g x) =
      levelHeckeOperator F' hF' h' U V g ((α.app (op V)).hom x) := by
  obtain ⟨W, hWU, hW⟩ := exists_doubleCosetRefinement U V g
  apply pullbackInclusion_injective F' h' hWU
  rw [← natTrans_pullback F' α, levelHeckeOperator_pullback F hF h g hWU hW,
    levelHeckeOperator_pullback F' hF' h' g hWU hW, map_sum]
  exact Finset.sum_congr rfl fun q _ => natTrans_pullback F' α _ x

/-- A transporter-natural isomorphism carries the tower fixed-vector comparison across the
two level presheaves. -/
theorem towerFixedVectorComparison_of_iso (α : (F₀) ≅ (F₀'))
    (h' : TowerFixedVectorComparison F') : TowerFixedVectorComparison F := by
  intro U
  let e := ((RestrictedLevelColimit.functor small (ModuleCat.{0} R) ⋙
    Action.forget (ModuleCat.{0} R) Gfᵐᵒᵖ).mapIso α).toLinearEquiv
  let eU := (α.app (op U)).toLinearEquiv
  have hleg (x : (F.obj (op U)).V) :
      e ((ι (F₀) U).hom x) = (ι (F₀') U).hom (eU x) :=
    congrArg (fun f => ModuleCat.Hom.hom f x) (ι_map α.hom U)
  refine ⟨?_, ?_⟩
  · intro x y heq
    exact eU.injective ((h' U).1 ((hleg x).symm.trans ((congrArg e heq).trans (hleg y))))
  · ext z
    have htrans (a : Gfᵐᵒᵖ) :
        e ((translate (F₀) a).hom z) = (translate (F₀') a).hom (e z) :=
      congrArg (fun f => ModuleCat.Hom.hom f z) (translate_map α.hom a)
    constructor
    · rintro ⟨x, rfl⟩ a ha
      apply e.injective
      rw [htrans, hleg]
      have hx : (ι (F₀') U).hom (eU x) ∈ Set.range (ι (F₀') U).hom := ⟨eU x, rfl⟩
      exact ((h' U).2 ▸ hx) a ha
    · intro hz
      have hz' : e z ∈ Set.range (ι (F₀') U).hom := by
        rw [(h' U).2]
        intro a ha
        rw [← htrans, hz a ha]
      obtain ⟨y, hy⟩ := hz'
      obtain ⟨x, rfl⟩ := eU.surjective y
      exact ⟨x, e.injective ((hleg x).trans hy)⟩

end Langlands.Shimura.SmallLevelGaloisTower
