import Langlands.Shimura.PEL.HarrisTaylorCMNormalTraceHecke
import Langlands.Shimura.LevelHeckeRelativeCohomology

/-! # Hecke-linear maps from transporter-natural comparisons of relative cohomology

Let `σG` be a representation of a group `G` on `W` commuting with an action of a pair `(𝔤, K)`.
For a subgroup `U` of `G`, the relative cohomology of the `U`-fixed vectors tensored with a
coefficient module carries the action of the Hecke algebra of `U`
(`fixedLevelTensorCohomologyModule`). Translation by `g` maps `U`-fixed vectors to `U'`-fixed
vectors whenever `g⁻¹ U' g ⊆ U` (`fixedLevelTranslate`).

For the small levels of the finite-adelic points of a rational algebra with involution and a
level-trivial presheaf `F`, a family of injective maps from the relative cohomology at each
level into `F`, compatible with the pullbacks of `F` along every transporter and with
translation by its ordinary element (`NaturalRelativeComparison`), gives a Hecke-linear
injection of the relative cohomology at a level into the fixed vectors of the tower of `F`
(`NaturalRelativeComparison.exists_heckeLinear_injective`). -/

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G K L W E : Type*} [Group G] [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G W} (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g)
  (hL : ∀ g x, σG g * σL x = σL x * σG g)

omit [Group K] [LieRing L] [LieAlgebra ℂ L] in
/-- Translation by `g` sends `U`-fixed vectors to `U'`-fixed vectors when `g⁻¹ U' g ⊆ U`. -/
theorem translate_mem_fixedVectors {U U' : Subgroup G} (g : G)
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (v : fixedVectors σG U) :
    σG g v.1 ∈ fixedVectors σG U' := fun u => by
  have h : σG (g⁻¹ * u * g) v.1 = v.1 := v.2 ⟨g⁻¹ * u * g, hg u u.2⟩
  change σG (u : G) (σG g v.1) = σG g v.1
  calc σG (u : G) (σG g v.1) = σG (g * (g⁻¹ * u * g)) v.1 := by
        rw [show g * (g⁻¹ * (u : G) * g) = (u : G) * g by group, map_mul, Module.End.mul_apply]
    _ = σG g v.1 := by rw [map_mul, Module.End.mul_apply, h]

/-- Translation by `g` from the `U`-fixed vectors to the `U'`-fixed vectors, for `g⁻¹ U' g ⊆ U`,
as an intertwiner of the induced `(𝔤, K)`-actions. -/
def fixedLevelTranslate {U U' : Subgroup G} (g : G) (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    coefficientIntertwiners (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
      (fixedLevelGroupAction U' σK hK) (fixedLevelLieAction U' σL hL) :=
  ⟨((σG g).comp (fixedVectors σG U).subtype).codRestrict (fixedVectors σG U')
      (translate_mem_fixedVectors g hg),
    mem_coefficientIntertwiners.mpr
      ⟨fun k v => Subtype.ext (by
          change σG g (σK k v.1) = σK k (σG g v.1)
          rw [← Module.End.mul_apply, hK, Module.End.mul_apply]),
        fun x v => Subtype.ext (by
          change σG g (σL x v.1) = σL x (σG g v.1)
          rw [← Module.End.mul_apply, hL, Module.End.mul_apply])⟩⟩

@[simp] theorem fixedLevelTranslate_apply_coe {U U' : Subgroup G} (g : G)
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (v : fixedVectors σG U) :
    ((fixedLevelTranslate σK σL hK hL g hg).1 v : W) = σG g v.1 :=
  rfl

theorem fixedLevelTranslate_congr {U U' : Subgroup G} {g g' : G} (h : g = g')
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (hg' : ∀ u ∈ U', g'⁻¹ * u * g' ∈ U) :
    fixedLevelTranslate σK σL hK hL g hg = fixedLevelTranslate σK σL hK hL g' hg' := by
  subst h
  rfl

variable (P : HarishChandraPair K L) (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (q : ℕ)

/-- The map on relative cohomology induced by translation by `g`. -/
abbrev fixedLevelTranslateCohomology {U U' : Subgroup G} (g : G)
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :=
  P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL
    (fixedLevelTranslate σK σL hK hL g hg)) q

theorem fixedLevelTranslateCohomology_congr {U U' : Subgroup G} {g g' : G} (h : g = g')
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (hg' : ∀ u ∈ U', g'⁻¹ * u * g' ∈ U) :
    fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g hg =
      fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g' hg' := by
  subst h
  rfl

omit [Group K] [LieRing L] [LieAlgebra ℂ L] in
theorem one_translate_mem {U U' : Subgroup G} (h : U' ≤ U) : ∀ u ∈ U', (1 : G)⁻¹ * u * 1 ∈ U :=
  fun u hu => by simpa using h hu

/-- On the `U`-fixed vectors, the Hecke element `t`, followed by the inclusion into the
`U'`-fixed vectors, is the sum over the support of `t` of the translations by the chosen coset
representatives. -/
theorem fixedLevelTranslate_hecke {U U' : Subgroup G} (h : U' ≤ U) (t : LevelHeckeAlgebra ℂ U)
    (hS : ∀ c ∈ (t : HeckeSpace ℂ U U).1.support, ∀ u ∈ U',
      (Quotient.out c : G)⁻¹ * u * Quotient.out c ∈ U) :
    coefficientIntertwinersComp
        ⟨Algebra.lsmul ℂ ℂ (fixedVectors σG U) t,
          hecke_mem_coefficientIntertwiners U σK σL hK hL t⟩
        (fixedLevelTranslate σK σL hK hL 1 (one_translate_mem h)) =
      ∑ c ∈ (t : HeckeSpace ℂ U U).1.support.attach,
        (t : HeckeSpace ℂ U U).1 c.1 •
          fixedLevelTranslate σK σL hK hL (Quotient.out c.1) (hS c.1 c.2) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change σG 1 (heckeAct σG U U t v : W) = _
  rw [map_one, Module.End.one_apply, heckeAct_apply σG U U (t : HeckeSpace ℂ U U) v, Finsupp.sum,
    ← Finset.sum_attach (t : HeckeSpace ℂ U U).1.support]
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    fixedLevelTranslate_apply_coe]

/-- Translation from level `U` to a smaller level after the Hecke action of `t` on relative
cohomology is the sum of the translations by the coset representatives of `t`. -/
theorem fixedLevelTranslateCohomology_hecke {U U' : Subgroup G} (h : U' ≤ U)
    (t : LevelHeckeAlgebra ℂ U)
    (hS : ∀ c ∈ (t : HeckeSpace ℂ U U).1.support, ∀ u ∈ U',
      (Quotient.out c : G)⁻¹ * u * Quotient.out c ∈ U)
    (x : P.tensorCohomology (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
      ξK ξL q) :
    letI := fixedLevelTensorCohomologyModule U σK σL hK hL P ξK ξL q
    fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q 1 (one_translate_mem h) (t • x) =
      ∑ c ∈ (t : HeckeSpace ℂ U U).1.support.attach,
        (t : HeckeSpace ℂ U U).1 c.1 •
          fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q (Quotient.out c.1) (hS c.1 c.2) x := by
  let _ := fixedLevelTensorCohomologyModule U σK σL hK hL P ξK ξL q
  let H : coefficientIntertwiners (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
      (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) :=
    ⟨Algebra.lsmul ℂ ℂ (fixedVectors σG U) t, hecke_mem_coefficientIntertwiners U σK σL hK hL t⟩
  have hsmul : t • x = P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL H) q x := by
    change P.cohomologyMap ⟨Algebra.lsmul ℂ ℂ _ t, _⟩ q x = _
    congr 2
  have hcomp := fixedLevelTranslate_hecke σK σL hK hL h t hS
  rw [hsmul, fixedLevelTranslateCohomology, ← LinearMap.comp_apply, ← P.cohomologyMap_comp,
    show coefficientIntertwinersComp (tensorRightCoefficientIntertwiners ξK ξL H)
        (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate σK σL hK hL 1
          (one_translate_mem h))) =
      tensorRightCoefficientIntertwiners ξK ξL (coefficientIntertwinersComp H
        (fixedLevelTranslate σK σL hK hL 1 (one_translate_mem h))) from
      Subtype.ext (TensorProduct.ext' fun v e => rfl),
    hcomp, map_sum]
  change P.cohomologyMapLinear q (∑ c ∈ _, _) x = _
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  rfl

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}

local notation "Gf" => σ.FiniteAdelicPoints
local notation "ordinary(" U ")" => (inverseOpposite (U).obj).subgroup
local notation "element(" b ")" => (MulOpposite.unop (b).hom.element)⁻¹

/-- The ordinary element of a transporter conjugates the ordinary source level into the
ordinary target level. -/
theorem element_conj_mem {V U : σ.SmallLevelCategory} (b : V ⟶ U) :
    ∀ u ∈ ordinary(V), (element(b))⁻¹ * u * element(b) ∈ ordinary(U) := by
  intro u hu
  have := b.hom.respects (MulOpposite.op u⁻¹) ((mem_inverseOpposite V.obj u).mp hu)
  rw [mem_inverseOpposite]
  convert this using 2
  apply MulOpposite.unop_injective
  simp [mul_assoc]

theorem ordinary_mono {V U : σ.SmallLevelCategory} (h : V.obj.subgroup ≤ U.obj.subgroup) :
    ordinary(V) ≤ ordinary(U) := fun u hu =>
  (mem_inverseOpposite U.obj u).mpr (h ((mem_inverseOpposite V.obj u).mp hu))

/-- The transporter from a level contained in `g⁻¹`-conjugate of `U`, with ordinary element `g`. -/
def transporterOfLe (g : Gf) {V U : σ.SmallLevelCategory}
    (h : V.obj.subgroup ≤
      (restrictedConj σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U).obj.subgroup) :
    V ⟶ U :=
  restrictedHom σ.LevelSufficientlySmall (K := V)
      (L := restrictedConj σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U) h ≫
    restrictedConjArrow σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U

theorem element_transporterOfLe (g : Gf) {V U : σ.SmallLevelCategory}
    (h : V.obj.subgroup ≤
      (restrictedConj σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U).obj.subgroup) :
    element(transporterOfLe g h) = g := by
  have hb : (transporterOfLe g h).hom.element = MulOpposite.op g⁻¹ := one_mul _
  rw [hb]
  exact inv_inv g

/-- Every finite set of finite-adelic elements admits a small refinement of `U` contained in the
conjugates `g U g⁻¹` (in ordinary terms) for every element `g` of the set. -/
theorem exists_conj_refinement (U : σ.SmallLevelCategory) (S : Finset Gf) :
    ∃ V : σ.SmallLevelCategory, V.obj.subgroup ≤ U.obj.subgroup ∧
      ∀ g ∈ S, V.obj.subgroup ≤
        (restrictedConj σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U).obj.subgroup := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨U, le_rfl, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert g S _ ih =>
    obtain ⟨V, hVU, hV⟩ := ih
    let V₀ := inf V.obj (restrictedConj σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U).obj
    have hV₀ : V₀.subgroup ≤ V.obj.subgroup := fun _ hx => hx.1
    refine ⟨⟨V₀, IsDownwardClosed.of_le hV₀ V.property⟩, hV₀.trans hVU, fun g' hg' => ?_⟩
    rcases Finset.mem_insert.mp hg' with rfl | hg'
    · exact fun _ hx => hx.2
    · exact hV₀.trans (hV g' hg')

variable {Γ : Type} [Monoid Γ]
  (F : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} ℂ) Γ) (hF : IsLevelTrivial F)
  {K L W E : Type} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ σ.FiniteAdelicPoints W} (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g)
  (hL : ∀ g x, σG g * σL x = σL x * σG g)
  (P : HarishChandraPair K L) (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (q : ℕ)

local notation "F₀" => F ⋙ Action.forget (ModuleCat.{0} ℂ) Γ
local notation "π" => (towerAction F hF).V.representation

/-- A transporter-natural family of injective maps from the relative cohomology of the
fixed vectors at each small level into a presheaf on small levels. Along a transporter
`b : V ⟶ U` the pullback of `F` corresponds to translation by the ordinary element of `b`. -/
structure NaturalRelativeComparison where
  /-- The comparison map at each small level. -/
  map : ∀ U : σ.SmallLevelCategory,
    P.tensorCohomology (fixedLevelGroupAction ordinary(U) σK hK)
      (fixedLevelLieAction ordinary(U) σL hL) ξK ξL q →ₗ[ℂ] (F.obj (op U)).V
  /-- Naturality along every transporter. -/
  naturality : ∀ {V U : σ.SmallLevelCategory} (b : V ⟶ U)
    (x : P.tensorCohomology (fixedLevelGroupAction ordinary(U) σK hK)
      (fixedLevelLieAction ordinary(U) σL hL) ξK ξL q),
    (F.map b.op).hom.hom (map U x) =
      map V (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q (element(b))
        (element_conj_mem b) x)
  /-- Each comparison map is injective. -/
  injective : ∀ U, Function.Injective (map U)

variable {F σK σL hK hL P ξK ξL q}

namespace NaturalRelativeComparison

variable (c : NaturalRelativeComparison F σK σL hK hL P ξK ξL q)

include hF in
/-- The image of a class at level `U` in the tower is the image of its translate to any
smaller level. -/
theorem ι_map_eq_translate {V U : σ.SmallLevelCategory} (h : V.obj.subgroup ≤ U.obj.subgroup)
    (x : P.tensorCohomology (fixedLevelGroupAction ordinary(U) σK hK)
      (fixedLevelLieAction ordinary(U) σL hL) ξK ξL q) :
    (ι (F₀) U).hom (c.map U x) =
      (ι (F₀) V).hom (c.map V (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q 1
        (one_translate_mem (ordinary_mono h)) x)) := by
  let b := restrictedHom σ.LevelSufficientlySmall (K := V) (L := U) h
  have he := towerLeg_apply_transporter F hF b (c.map U x)
  have hb : element(b) = 1 := by
    change (MulOpposite.unop (1 : Gfᵐᵒᵖ))⁻¹ = 1
    simp
  rw [hb, map_one, Module.End.one_apply, c.naturality b x] at he
  rw [← he, fixedLevelTranslateCohomology_congr σK σL hK hL P ξK ξL q hb (element_conj_mem b)
    (one_translate_mem (ordinary_mono h))]

include hF in
/-- The image in the tower of the translate by a transporter. -/
theorem representation_ι_map {V U : σ.SmallLevelCategory} (g : Gf)
    (h : V.obj.subgroup ≤
      (restrictedConj σ.LevelSufficientlySmall (MulOpposite.op g⁻¹) U).obj.subgroup)
    (hg : ∀ u ∈ ordinary(V), g⁻¹ * u * g ∈ ordinary(U))
    (x : P.tensorCohomology (fixedLevelGroupAction ordinary(U) σK hK)
      (fixedLevelLieAction ordinary(U) σL hL) ξK ξL q) :
    π g ((ι (F₀) U).hom (c.map U x)) =
      (ι (F₀) V).hom (c.map V (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g hg x)) := by
  let b := transporterOfLe g h
  have he := towerLeg_apply_transporter F hF b (c.map U x)
  rw [element_transporterOfLe, c.naturality b x] at he
  rw [← he, fixedLevelTranslateCohomology_congr σK σL hK hL P ξK ξL q
    (element_transporterOfLe g h) (element_conj_mem b) hg]

include hF in
/-- The image in the tower of the Hecke action of `t` on a class at level `U` is the sum, over the
support of `t`, of the translates of its image by the chosen coset representatives. -/
theorem ι_map_hecke (U : σ.SmallLevelCategory) (t : LevelHeckeAlgebra ℂ ordinary(U))
    (x : P.tensorCohomology (fixedLevelGroupAction ordinary(U) σK hK)
      (fixedLevelLieAction ordinary(U) σL hL) ξK ξL q) :
    letI := fixedLevelTensorCohomologyModule ordinary(U) σK σL hK hL P ξK ξL q
    (ι (F₀) U).hom (c.map U (t • x)) =
      ∑ d ∈ (t : HeckeSpace ℂ ordinary(U) ordinary(U)).1.support.attach,
        (t : HeckeSpace ℂ ordinary(U) ordinary(U)).1 d.1 •
          π (Quotient.out d.1) ((ι (F₀) U).hom (c.map U x)) := by
  classical
  obtain ⟨V, hVU, hV⟩ := exists_conj_refinement U
    ((t : HeckeSpace ℂ ordinary(U) ordinary(U)).1.support.image fun d => Quotient.out d)
  have hS : ∀ d ∈ (t : HeckeSpace ℂ ordinary(U) ordinary(U)).1.support, ∀ u ∈ ordinary(V),
      (Quotient.out d : σ.FiniteAdelicPoints)⁻¹ * u * Quotient.out d ∈ ordinary(U) :=
    fun d hd u hu => (mem_inverseOpposite_restrictedConj (Quotient.out d) U u).mp
      (ordinary_mono (hV _ (Finset.mem_image_of_mem _ hd)) hu)
  rw [c.ι_map_eq_translate hF hVU, fixedLevelTranslateCohomology_hecke σK σL hK hL P ξK ξL q
    (ordinary_mono hVU) t hS x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul, c.representation_ι_map hF (Quotient.out d.1)
    (hV _ (Finset.mem_image_of_mem _ d.2)) (hS d.1 d.2)]

include c in
/-- A transporter-natural family of injective comparisons gives, under the fixed-vector
comparison of the presheaf, a Hecke-linear injection of the relative cohomology at a level into
the vectors of the tower fixed by that level. -/
theorem exists_heckeLinear_injective (hfix : TowerFixedVectorComparison F)
    (U : σ.SmallLevelCategory) :
    letI := fixedLevelTensorCohomologyModule ordinary(U) σK σL hK hL P ξK ξL q
    ∃ f : P.tensorCohomology (fixedLevelGroupAction ordinary(U) σK hK)
        (fixedLevelLieAction ordinary(U) σL hL) ξK ξL q →ₗ[LevelHeckeAlgebra ℂ ordinary(U)]
        fixedVectors π ordinary(U),
      Function.Injective f := by
  let _ := fixedLevelTensorCohomologyModule ordinary(U) σK σL hK hL P ξK ξL q
  refine ⟨{ toFun := fun x => towerFixedLegEquiv F hF hfix U (c.map U x)
            map_add' := fun x y => by simp only [map_add]
            map_smul' := fun t x => Subtype.ext ?_ },
    fun x y hxy => c.injective U ((towerFixedLegEquiv F hF hfix U).injective hxy)⟩
  rw [RingHom.id_apply, LevelHeckeAlgebra.smul_def,
    heckeAct_apply π ordinary(U) ordinary(U) (t : HeckeSpace ℂ ordinary(U) ordinary(U)),
    towerFixedLegEquiv_apply_coe, towerFixedLegEquiv_apply_coe, c.ι_map_hecke hF U t x,
    Finsupp.sum]
  exact Finset.sum_attach (t : HeckeSpace ℂ ordinary(U) ordinary(U)).1.support fun a =>
    (t : HeckeSpace ℂ ordinary(U) ordinary(U)).1 a • π (Quotient.out a) ((ι (F₀) U).hom (c.map U x))

end NaturalRelativeComparison

end Langlands.Shimura.SmallLevelGaloisTower
