import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Linear.Basic

/-! # Filling in the intermediate powers of an inverse system of reductions -/

noncomputable section

namespace Langlands.Cohomology.PowerReductionRefinement

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v'

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
variable (a : R) (L : ℕᵒᵖ ⥤ C)

private theorem scalarPower_comp_eq_zero {M N : C} {n m : ℕ} (h : n ≤ m) (g : M ⟶ N)
    (hg : (a ^ n • 𝟙 M) ≫ g = 0) : (a ^ m • 𝟙 M) ≫ g = 0 := by
  have hg' : a ^ n • g = 0 := by simpa only [Linear.smul_comp, Category.id_comp] using hg
  rw [← Nat.sub_add_cancel h, pow_add, Linear.smul_comp, Category.id_comp,
    mul_smul, hg', smul_zero]

private theorem scalarPower_naturality (n : ℕ) {M N : C} (g : M ⟶ N) :
    (a ^ n • 𝟙 M) ≫ g = g ≫ (a ^ n • 𝟙 N) := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- In degree `n`, take the quotient of the original stage by `a ^ n`.
The transition maps are induced from the original diagram. -/
def refinedPowerSystem : ℕᵒᵖ ⥤ C where
  obj i := cokernel (a ^ i.unop • 𝟙 (L.obj i))
  map {i j} f := cokernel.desc _ (L.map f ≫ cokernel.π (a ^ j.unop • 𝟙 (L.obj j))) (by
    rw [← Category.assoc, scalarPower_naturality, Category.assoc]
    rw [scalarPower_comp_eq_zero a (leOfHom f.unop) _
      (cokernel.condition (a ^ j.unop • 𝟙 (L.obj j))), comp_zero])
  map_id i := by
    apply (cancel_epi (cokernel.π (a ^ i.unop • 𝟙 (L.obj i)))).mp
    simp
  map_comp f g := by
    apply (cancel_epi (cokernel.π _)).mp
    simp [Category.assoc]

/-- The maps from the original stages to the interpolated quotients. -/
def refinedPowerProjection : L ⟶ refinedPowerSystem a L where
  app i := cokernel.π (a ^ i.unop • 𝟙 (L.obj i))
  naturality _ _ _ := (cokernel.π_desc _ _ _).symm

/-- A map of inverse systems induces a map on the intermediate quotients. -/
def refinedPowerMap {L' M : ℕᵒᵖ ⥤ C} (α : L' ⟶ M) :
    refinedPowerSystem a L' ⟶ refinedPowerSystem a M where
  app i := cokernel.desc _ (α.app i ≫ (refinedPowerProjection a M).app i) (by
    rw [← Category.assoc, scalarPower_naturality, Category.assoc]
    exact (congrArg (fun f => α.app i ≫ f) (cokernel.condition _)).trans comp_zero)
  naturality i j f := by
    have : Epi ((refinedPowerProjection a L').app i) :=
      inferInstanceAs (Epi (cokernel.π (a ^ i.unop • 𝟙 (L'.obj i))))
    apply (cancel_epi ((refinedPowerProjection a L').app i)).mp
    have hL' := ((refinedPowerProjection a L').naturality f).symm
    have hM := ((refinedPowerProjection a M).naturality f).symm
    simp only [reassoc_of% hL']
    change L'.map f ≫ cokernel.π _ ≫ cokernel.desc _ _ _ =
      cokernel.π _ ≫ cokernel.desc _ _ _ ≫ (refinedPowerSystem a M).map f
    rw [cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc, hM, ← Category.assoc,
      ← Category.assoc, α.naturality]

/-- The maps on the intermediate quotients commute with the original
quotient projections. -/
@[reassoc]
theorem refinedPowerMap_app_projection {L' M : ℕᵒᵖ ⥤ C} (α : L' ⟶ M) (i : ℕᵒᵖ) :
    (refinedPowerProjection a L').app i ≫ (refinedPowerMap a α).app i =
      α.app i ≫ (refinedPowerProjection a M).app i :=
  cokernel.π_desc _ _ _

/-- At indices `n ≤ m`, the transition from degree `m` to degree `n` is the
cokernel of multiplication by `a ^ (r n)` on the degree `m` object. -/
def IsPowerCokernelSystem (r : ℕ → ℕ) : Prop :=
  ∀ (n m : ℕ) (h : n ≤ m),
    ∃ (w : (a ^ r n • 𝟙 (L.obj (op m))) ≫ L.map (homOfLE h).op = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ (L.map (homOfLE h).op) w))

/-- The interpolated transitions are the cokernels for the intermediate
powers. This uses the original cokernel property and `n ≤ r n`. -/
theorem refinedPowerSystem_isPowerCokernelSystem {r : ℕ → ℕ} (hr : ∀ n, n ≤ r n)
    (hL : IsPowerCokernelSystem a L r) :
    IsPowerCokernelSystem a (refinedPowerSystem a L) id := by
  intro n m h
  let f : (op m : ℕᵒᵖ) ⟶ op n := (homOfLE h).op
  let g := L.map f
  let z := (refinedPowerSystem a L).map f
  let π (i : ℕ) : L.obj (op i) ⟶ (refinedPowerSystem a L).obj (op i) :=
    cokernel.π (a ^ i • 𝟙 (L.obj (op i)))
  have (i : ℕ) : Epi (π i) := inferInstanceAs (Epi (cokernel.π (a ^ i • 𝟙 (L.obj (op i)))))
  have hπ : π m ≫ z = g ≫ π n := ((refinedPowerProjection a L).naturality f).symm
  obtain ⟨w, ⟨hg⟩⟩ := hL n m h
  have : Epi g := Cofork.IsColimit.epi hg
  have : Epi z := by
    have : Epi (π m ≫ z) := by
      rw [hπ]
      exact epi_comp g (cokernel.π (a ^ n • 𝟙 (L.obj (op n))))
    exact epi_of_epi (π m) z
  have hzero : (a ^ n • 𝟙 ((refinedPowerSystem a L).obj (op n))) = 0 := by
    apply (cancel_epi (π n)).mp
    rw [← scalarPower_naturality a n (π n), comp_zero]
    exact cokernel.condition _
  have hz : (a ^ n • 𝟙 ((refinedPowerSystem a L).obj (op m))) ≫ z = 0 :=
    (scalarPower_naturality a n z).trans (by rw [hzero, comp_zero])
  refine ⟨hz, ⟨CokernelCofork.IsColimit.ofπ' z hz ?_⟩⟩
  intro M k hk
  have hq : (a ^ n • 𝟙 (L.obj (op m))) ≫ π m ≫ k = 0 := by
    rw [← Category.assoc, scalarPower_naturality a n (π m), Category.assoc, hk, comp_zero]
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hg (π m ≫ k)
    (scalarPower_comp_eq_zero a (hr n) (π m ≫ k) hq)
  change g ≫ l = π m ≫ k at hl
  have hl' : (a ^ n • 𝟙 (L.obj (op n))) ≫ l = 0 := by
    apply (cancel_epi g).mp
    rw [← Category.assoc, ← scalarPower_naturality a n g, Category.assoc, hl, hq, comp_zero]
  refine ⟨cokernel.desc _ l hl', ?_⟩
  apply (cancel_epi (π m)).mp
  rw [← Category.assoc, hπ, Category.assoc]
  change g ≫ cokernel.π (a ^ n • 𝟙 (L.obj (op n))) ≫ cokernel.desc _ l hl' = _
  rw [cokernel.π_desc, hl]

section Comparison

variable {r : ℕ → ℕ} (hr : ∀ n, n ≤ r n) (hL : IsPowerCokernelSystem a L r)

private def refinedStageIso (i : ℕᵒᵖ) :
    (refinedPowerSystem a L).obj (op (r i.unop)) ≅ L.obj i :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (hL i.unop (r i.unop) (hr i.unop)).choose_spec.some

@[reassoc]
private theorem refinedStageIso_π (i : ℕᵒᵖ) :
    cokernel.π (a ^ r i.unop • 𝟙 (L.obj (op (r i.unop)))) ≫ (refinedStageIso a L hr hL i).hom =
      L.map (homOfLE (hr i.unop)).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (a ^ r i.unop • 𝟙 (L.obj (op (r i.unop)))))
    (hL i.unop (r i.unop) (hr i.unop)).choose_spec.some WalkingParallelPair.one

/-- Reindexing the interpolated system by the original exponent function
recovers the original system, with the comparison induced by the transitions. -/
def refinedPowerReindexIso (hm : Monotone r) :
    hm.functor.op ⋙ refinedPowerSystem a L ≅ L :=
  NatIso.ofComponents (refinedStageIso a L hr hL) (by
    intro i j f
    apply (cancel_epi (cokernel.π (a ^ r i.unop • 𝟙 (L.obj (op (r i.unop)))))).mp
    have hn := (refinedPowerProjection a L).naturality (hm.functor.op.map f)
    change L.map (hm.functor.op.map f) ≫ cokernel.π (a ^ r j.unop • 𝟙 (L.obj (op (r j.unop)))) =
        cokernel.π (a ^ r i.unop • 𝟙 (L.obj (op (r i.unop)))) ≫
          (refinedPowerSystem a L).map (hm.functor.op.map f) at hn
    change _ ≫ ((refinedPowerSystem a L).map (hm.functor.op.map f) ≫
      (refinedStageIso a L hr hL j).hom) = _ ≫ ((refinedStageIso a L hr hL i).hom ≫ L.map f)
    rw [← reassoc_of% hn, refinedStageIso_π, refinedStageIso_π_assoc,
      ← L.map_comp, ← L.map_comp]
    exact congrArg L.map (Subsingleton.elim _ _))

/-- Reindexing the maps on intermediate quotients recovers the original maps
under the comparisons with the original systems. -/
theorem refinedPowerReindexIso_naturality (hm : Monotone r) {M : ℕᵒᵖ ⥤ C}
    (hM : IsPowerCokernelSystem a M r) (α : L ⟶ M) :
    Functor.whiskerLeft hm.functor.op (refinedPowerMap a α) ≫
        (refinedPowerReindexIso a M hr hM hm).hom =
      (refinedPowerReindexIso a L hr hL hm).hom ≫ α := by
  apply NatTrans.ext
  funext i
  change (refinedPowerMap a α).app (op (r i.unop)) ≫ (refinedStageIso a M hr hM i).hom =
      (refinedStageIso a L hr hL i).hom ≫ α.app i
  have : Epi ((refinedPowerProjection a L).app (op (r i.unop))) :=
    inferInstanceAs (Epi (cokernel.π (a ^ r i.unop • 𝟙 (L.obj (op (r i.unop))))))
  apply (cancel_epi ((refinedPowerProjection a L).app (op (r i.unop)))).mp
  have hLi : (refinedPowerProjection a L).app (op (r i.unop)) ≫
      (refinedStageIso a L hr hL i).hom = L.map (homOfLE (hr i.unop)).op :=
    refinedStageIso_π a L hr hL i
  have hMi : (refinedPowerProjection a M).app (op (r i.unop)) ≫
      (refinedStageIso a M hr hM i).hom = M.map (homOfLE (hr i.unop)).op :=
    refinedStageIso_π a M hr hM i
  rw [refinedPowerMap_app_projection_assoc, hMi, reassoc_of% hLi, α.naturality]

end Comparison

/-- A nondecreasing function of the natural numbers that dominates the identity
gives an initial reindexing of an inverse system. -/
theorem initial_of_le_reindex {r : ℕ → ℕ} (hm : Monotone r) (hr : ∀ n, n ≤ r n) :
    hm.functor.op.Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro j
    exact ⟨j, ⟨(homOfLE (hr j.unop)).op⟩⟩
  · intro _ c s t
    exact ⟨c, 𝟙 _, congrArg (fun f => hm.functor.op.map (𝟙 c) ≫ f) (Subsingleton.elim s t)⟩

/-- Filling in the intermediate powers preserves the limit even after
applying a functor to the stages. -/
def refinedPowerLimitIso {r : ℕ → ℕ} (hm : Monotone r) (hr : ∀ n, n ≤ r n)
    (hL : IsPowerCokernelSystem a L r) {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [HasLimit (L ⋙ F)] [HasLimit (refinedPowerSystem a L ⋙ F)] :
    limit (L ⋙ F) ≅ limit (refinedPowerSystem a L ⋙ F) := by
  have : hm.functor.op.Initial := initial_of_le_reindex hm hr
  exact HasLimit.isoOfNatIso
      (Functor.isoWhiskerRight (refinedPowerReindexIso a L hr hL hm).symm F ≪≫
        Functor.associator hm.functor.op (refinedPowerSystem a L) F) ≪≫
    Functor.Initial.limitIso hm.functor.op (refinedPowerSystem a L ⋙ F)

end Langlands.Cohomology.PowerReductionRefinement
