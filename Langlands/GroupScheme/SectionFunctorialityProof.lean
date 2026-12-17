import Langlands.GroupScheme.SectionFunctoriality
import Langlands.GroupScheme.SectionScalingPoints

/-! # Frame compatibility by schematic density -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

open Scaling

variable {S : Scheme.{u}} {G : GroupScheme S} {C Z T V : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    {U : Z.left.Opens} {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

theorem sectionAt_eq_eval (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) (j : T ⟶ total b ε)
    (hp : param j = x ≫ χ) (hi : incl j = g) :
    sectionAt b χ ε f x g hg = eval f j x hp := by
  have h : b.act g ((x ≫ χ) ≫ ε) = (x ≫ χ) ≫ ε := by rw [Category.assoc, hg]
  let k := pack ε (x ≫ χ) g h
  have he : k = j := Scaling.ext ((pack_param _ _ _).trans hp.symm)
    ((pack_incl _ _ _).trans hi.symm)
  subst j
  rfl

theorem sectionAt_naturality (p : V ⟶ T) (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) (y : V ⟶ Z) (h : V ⟶ G.X)
    (hh : b.act h (y ≫ χ ≫ ε) = y ≫ χ ≫ ε)
    (hx : p ≫ x = y) (he : p ≫ g = h) :
    p ≫ sectionAt b χ ε f x g hg = sectionAt b χ ε f y h hh := by
  have hk : b.act g ((x ≫ χ) ≫ ε) = (x ≫ χ) ≫ ε := by rw [Category.assoc, hg]
  let j := pack ε (x ≫ χ) g hk
  have hj : param j = x ≫ χ := pack_param _ _ _
  have hi : incl j = g := pack_incl _ _ _
  have hj' : param (p ≫ j) = y ≫ χ := by
    unfold param
    rw [Category.assoc, show j ≫ basePoint _ = _ from hj, ← Category.assoc p x, hx]
  have hi' : incl (p ≫ j) = h := by rw [incl_comp, hi, he]
  rw [sectionAt_eq_eval _ _ _ j hj hi, sectionAt_eq_eval _ _ _ _ hj' hi']
  exact eval_naturality p _ _ _ _ _ _ rfl hx

theorem sectionAt_fixed (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    b.act (sectionAt b χ ε f x g hg) x = x := by
  have hk : b.act g ((x ≫ χ) ≫ ε) = (x ≫ χ) ≫ ε := by rw [Category.assoc, hg]
  rw [sectionAt_eq_eval _ _ _ _ (pack_param _ _ hk) (pack_incl _ _ hk)]
  exact eval_fixed _ _ _

/-- Evaluation at a translate of the section is conjugation by the translating point. -/
theorem sectionAt_conjugate (hf : IsSectionExtension b χ ε U f)
    (he : IsEquivariantExtension b χ ε f)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U) (hs : ε ≫ χ = 𝟙 C)
    (x : T ⟶ Z) (g : T ⟶ G.X) (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
    (t : T ⟶ G.X) (ht : b.act t (x ≫ χ ≫ ε) = x) :
    sectionAt b χ ε f x g hg = t * g * t⁻¹ := by
  have hk : b.act g ((x ≫ χ) ≫ ε) = (x ≫ χ) ≫ ε := by rw [Category.assoc, hg]
  let j := pack ε (x ≫ χ) g hk
  have hj : param j = x ≫ χ := pack_param _ _ _
  have hi : incl j = g := pack_incl _ _ _
  have h₁ : param j = ((x ≫ χ) ≫ ε) ≫ χ := by rw [Category.assoc, hs, Category.comp_id, hj]
  have h₂ : b.act t ((x ≫ χ) ≫ ε) = x := by rw [Category.assoc, ht]
  have h₃ (y z : T ⟶ Z) (hy : param j = y ≫ χ) (hz : param j = z ≫ χ)
      (h : b.act t y = z) : eval f j z hz = t * eval f j y hy * t⁻¹ := by
    subst z
    exact he t y j.left (congrArg Over.Hom.left hy) (congrArg Over.Hom.left hz)
  rw [sectionAt_eq_eval _ _ _ j hj hi, h₃ _ _ h₁ hj h₂, eval_section hf hu hs, hi]

namespace SectionFunctoriality

variable (α : G ⟶ G) (v : Z ⟶ Z)
    (ha : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ Z),
      b.act (g ≫ α.hom.hom) (x ≫ v) = b.act g x ≫ v)
    (hv : v ≫ χ ≫ ε = χ ≫ ε ≫ v)

include ha hv in
theorem move (x : T ⟶ Z) (g : T ⟶ G.X) (z : T ⟶ Z)
    (hg : b.act g (x ≫ χ ≫ ε) = z) :
    b.act (g ≫ α.hom.hom) ((x ≫ v) ≫ χ ≫ ε) = z ≫ v := by
  rw [Category.assoc, hv, ← Category.assoc χ, ← Category.assoc x, ha, hg]

include ha hv in
theorem fixed (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    b.act (g ≫ α.hom.hom) ((x ≫ v) ≫ χ ≫ ε) = (x ≫ v) ≫ χ ≫ ε := by
  rw [move α v ha hv x g _ hg, Category.assoc x v, hv, Category.assoc, Category.assoc χ]

variable [IsSeparated G.X.hom] [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left]
    [QuasiCompact (sectionOrbit b ε).left]

include ha hv in
theorem flat (hf : IsSectionExtension b χ ε U f) (he : IsEquivariantExtension b χ ε f)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U)
    (hi : b.hom ≫ χ = snd G.X Z ≫ χ) (hs : ε ≫ χ = 𝟙 C)
    (x : T ⟶ Z) [Flat x.left] (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    sectionAt b χ ε f (x ≫ v) (g ≫ α.hom.hom) (fixed α v ha hv x g hg) =
      sectionAt b χ ε f x g hg ≫ α.hom.hom := by
  let o := sectionOrbit b ε
  let W := Over.mk (pullback.fst x.left o.left ≫ T.hom)
  let p : W ⟶ T := Over.homMk (pullback.fst x.left o.left) rfl
  let q : W ⟶ G.X ⊗ C := Over.homMk (pullback.snd x.left o.left)
    (by rw [← o.w, ← Category.assoc, ← pullback.condition, Category.assoc, x.w]; rfl)
  let t := q ≫ fst G.X C
  have hp : p ≫ x = q ≫ o := Over.OverMorphism.ext pullback.condition
  have ht : b.act t ((p ≫ x) ≫ χ ≫ ε) = p ≫ x := by
    rw [hp, Category.assoc, ← Category.assoc o, sectionOrbit_comp b χ ε hi hs]
    exact (b.naturality q (fst G.X C) (snd G.X C ≫ ε)).symm
  have hg' : b.act (p ≫ g) ((p ≫ x) ≫ χ ≫ ε) = (p ≫ x) ≫ χ ≫ ε := by
    rw [Category.assoc, ← b.naturality, hg]
  apply SchematicHomEquality.over_hom_ext _ _ (pullback.fst x.left o.left)
  have h₁ := sectionAt_naturality (f := f) p _ _ (fixed α v ha hv x g hg) _ _
    (fixed α v ha hv _ _ hg') (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  have h₂ := sectionAt_naturality (f := f) p _ _ hg _ _ hg' rfl rfl
  have h : p ≫ sectionAt b χ ε f (x ≫ v) (g ≫ α.hom.hom) (fixed α v ha hv x g hg) =
      p ≫ sectionAt b χ ε f x g hg ≫ α.hom.hom := by
    rw [h₁, ← Category.assoc, h₂,
      sectionAt_conjugate hf he hu hs _ _ _ _ (move α v ha hv _ _ _ ht),
      sectionAt_conjugate hf he hu hs _ _ _ _ ht, MonObj.mul_comp, MonObj.mul_comp,
      GrpObj.inv_comp]
  exact congrArg Over.Hom.left h

end SectionFunctoriality

open SectionFunctoriality

/-- Prove the identity on the flat universal family, then evaluate on each test. -/
theorem sectionFunctoriality : SectionFunctorialityStatement.{u} := by
  intro S G Z C _ b χ ε _ _ _ U hi hs hu f hf he α v ha hv T x g hg
  refine ⟨fixed α v ha hv x g hg, ?_⟩
  let J := fibreGroup b ε
  let r := pullback.snd J.X.hom χ.left
  let W := Over.mk (r ≫ Z.hom)
  let y : W ⟶ Z := Over.homMk r rfl
  let j : W ⟶ total b ε := Over.homMk (pullback.fst J.X.hom χ.left) (by
    change pullback.fst J.X.hom χ.left ≫ J.X.hom ≫ C.hom = r ≫ Z.hom
    rw [← Category.assoc, pullback.condition, Category.assoc, χ.w])
  have hy : param j = y ≫ χ := Over.OverMorphism.ext pullback.condition
  have hj : param j = ((y ≫ χ) ≫ ε) ≫ χ := by rw [Category.assoc, hs, Category.comp_id, hy]
  have hk : b.act (incl j) (y ≫ χ ≫ ε) = y ≫ χ ≫ ε := by
    have h := eval_fixed (f := f) j _ hj
    rwa [eval_section hf hu hs, Category.assoc] at h
  have : Flat y.left := inferInstanceAs (Flat r)
  have h := SectionFunctoriality.flat α v ha hv hf he hu hi hs y (incl j) hk
  have hm : b.act g ((x ≫ χ) ≫ ε) = (x ≫ χ) ≫ ε := by rw [Category.assoc, hg]
  let k := pack ε (x ≫ χ) g hm
  have hparam : param k = x ≫ χ := pack_param _ _ _
  let l := pullback.lift k.left x.left (show k.left ≫ J.X.hom = x.left ≫ χ.left
    from congrArg Over.Hom.left hparam)
  let p : T ⟶ W := Over.homMk l (by
    change l ≫ r ≫ Z.hom = T.hom
    rw [← Category.assoc, show l ≫ r = x.left from pullback.lift_snd _ _ _, x.w])
  have hx : p ≫ y = x := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hp : p ≫ j = k := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hq : p ≫ incl j = g := by rw [← incl_comp, hp]; exact pack_incl _ _ _
  have h₁ := sectionAt_naturality (f := f) p _ _ (fixed α v ha hv y (incl j) hk) _ _
    (fixed α v ha hv x g hg) (by rw [← Category.assoc, hx]) (by rw [← Category.assoc, hq])
  have h₂ := sectionAt_naturality (f := f) p _ _ hk _ _ hg hx hq
  rw [← h₁, h, ← Category.assoc, h₂]

end Langlands.GroupScheme.ActionStabilizer
