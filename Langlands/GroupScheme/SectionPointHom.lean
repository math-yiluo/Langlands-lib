import Langlands.GroupScheme.SectionFunctorialityProof
import Langlands.GroupScheme.SemidirectProduct

/-! # Multiplicativity and detection of section comparisons on points -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Scaling

variable {S : Scheme.{u}} {G : GroupScheme S} {C Z T : Over S}
  {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

namespace SectionPoint

theorem fibre_proj (b : SchemeAction G Z) (ε : C ⟶ Z) :
    (fibreInclusion b ε).hom.hom.left ≫ pullback.fst G.X.hom C.hom =
      pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  change (((baseChange ε.left).map (stabilizerHom b)).hom.hom.left ≫
    (Descent.pullbackComparison Z.hom ε.left C.hom ε.w G).hom.hom.hom.left) ≫ _ = _
  rw [Category.assoc, Descent.pullbackComparison_hom_fst, ← Category.assoc]
  exact (congrArg (· ≫ pullback.fst G.X.hom Z.hom) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (stabIncl_left_fst b)))

/-- Evaluate a homomorphism into the constant group over a parameter. -/
def read {H : GroupScheme C.left} (i : H ⟶ (baseChange C.hom).obj G) (c : T ⟶ C) :
    (Over.mk c.left ⟶ H.X) →* (T ⟶ G.X) where
  toFun j := (Over.isoMk (Iso.refl _) c.w : T ≅ (Over.map C.hom).obj (Over.mk c.left)).hom ≫
    baseChangePointsEquiv C.hom G _ (j ≫ i.hom.hom)
  map_one' := by rw [MonObj.one_comp, map_one, MonObj.comp_one]
  map_mul' _ _ := by rw [MonObj.mul_comp, map_mul, MonObj.comp_mul]

theorem read_left {H : GroupScheme C.left} (i : H ⟶ (baseChange C.hom).obj G) (c : T ⟶ C)
    (j : Over.mk c.left ⟶ H.X) :
    (read i c j).left = j.left ≫ i.hom.hom.left ≫ pullback.fst G.X.hom C.hom := by
  change (_ ≫ baseChangePointsEquiv C.hom G _ (j ≫ i.hom.hom)).left = _
  rw [Over.comp_left, baseChangePointsEquiv_left, Over.comp_left, Category.assoc]
  exact Category.id_comp _

theorem read_fibre (c : T ⟶ C) (j : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    read (fibreInclusion b ε) c j = incl (totalPoint (J := fibreGroup b ε) c j) := by
  apply Over.OverMorphism.ext
  rw [read_left, fibre_proj, incl_left]
  rfl

theorem incl_fixed (j : T ⟶ total b ε) : b.act (incl j) (param j ≫ ε) = param j ≫ ε := by
  have h : (j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left) ≫ (stabProj b).left =
      (param j ≫ ε).left := by
    change (j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left) ≫
      (stabilizerGroup b).X.hom = (j.left ≫ pullback.snd (stabilizerGroup b).X.hom ε.left) ≫ ε.left
    rw [Category.assoc, pullback.condition, Category.assoc]
  let u : T ⟶ stab b := Over.homMk (j.left ≫ pullback.fst (stabilizerGroup b).X.hom ε.left)
    (by rw [← (stabProj b).w, ← Category.assoc, h, (param j ≫ ε).w])
  have hu : u ≫ stabProj b = param j ≫ ε := Over.OverMorphism.ext h
  change b.act (u ≫ stabGroup b) _ = _
  simpa only [b.naturality, hu] using congrArg (u ≫ ·) (act_stabGroup_stabProj b)

theorem read_fixed (c : T ⟶ C) (j : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    b.act (read (fibreInclusion b ε) c j) (c ≫ ε) = c ≫ ε := by
  rw [read_fibre]
  simpa only [totalPoint_param] using incl_fixed (totalPoint (J := fibreGroup b ε) c j)

theorem exists_input (c : T ⟶ C) (g : T ⟶ G.X) (hg : b.act g (c ≫ ε) = c ≫ ε) :
    ∃ j : Over.mk c.left ⟶ (fibreGroup b ε).X, read (fibreInclusion b ε) c j = g := by
  let j := pack ε c g hg
  refine ⟨Over.homMk j.left (congrArg Over.Hom.left (pack_param _ _ hg)), ?_⟩
  rw [read_fibre]
  exact pack_incl _ _ hg

theorem read_eval (x : T ⟶ Z) (j : Over.mk (x ≫ χ).left ⟶ (fibreGroup b ε).X)
    (hg : b.act (read (fibreInclusion b ε) (x ≫ χ) j) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    sectionAt b χ ε f x (read (fibreInclusion b ε) (x ≫ χ) j) hg =
      Scaling.evalHom f x (x ≫ χ) rfl j := by
  rw [sectionAt_eq_eval _ _ _ _ (totalPoint_param _ j) (read_fibre _ j).symm,
    evalHom_apply]

end SectionPoint

open SectionPoint

theorem sectionAt_mul (x : T ⟶ Z) (g h : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
    (hh : b.act h (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
    (hgh : b.act (g * h) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    sectionAt b χ ε f x (g * h) hgh =
      sectionAt b χ ε f x g hg * sectionAt b χ ε f x h hh := by
  obtain ⟨j, rfl⟩ := exists_input (b := b) (ε := ε) (x ≫ χ) g (by rw [Category.assoc, hg])
  obtain ⟨l, rfl⟩ := exists_input (b := b) (ε := ε) (x ≫ χ) h (by rw [Category.assoc, hh])
  have hm : b.act (read (fibreInclusion b ε) (x ≫ χ) (j * l)) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε := by
    rw [map_mul, hgh]
  have e := read_eval (f := f) x (j * l) hm
  simp only [map_mul] at e
  rw [read_eval x j hg, read_eval x l hh]
  exact e

namespace SectionPoint

abbrev source (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) :=
  (baseChange χ.left).obj (fibreGroup b ε)

def input (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (x : T ⟶ Z) :
    (Over.mk x.left ⟶ (source b χ ε).X) →* (T ⟶ G.X) :=
  (read (fibreInclusion b ε) (x ≫ χ)).comp
    (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).toMonoidHom

theorem input_left (x : T ⟶ Z) (j : Over.mk x.left ⟶ (source b χ ε).X) :
    (input b χ ε x j).left = j.left ≫ pullback.fst (fibreGroup b ε).X.hom χ.left ≫
      pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  change (read (fibreInclusion b ε) (x ≫ χ)
    (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left) j)).left = _
  rw [read_left, fibre_proj, baseChangePointsEquiv_left, Category.assoc]

theorem input_fixed (x : T ⟶ Z) (j : Over.mk x.left ⟶ (source b χ ε).X) :
    b.act (input b χ ε x j) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε := by
  rw [← Category.assoc]
  exact read_fixed (x ≫ χ) (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left) j)

theorem input_surj (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    ∃ j : Over.mk x.left ⟶ (source b χ ε).X, input b χ ε x j = g := by
  obtain ⟨l, hl⟩ := exists_input (b := b) (ε := ε) (x ≫ χ) g (by rw [Category.assoc, hg])
  obtain ⟨j, hj⟩ := (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).surjective l
  exact ⟨j, (congrArg (read (fibreInclusion b ε) (x ≫ χ)) hj).trans hl⟩

theorem output_left (x : T ⟶ Z) (j : Over.mk x.left ⟶ (stabilizerGroup b).X) :
    (read (stabilizerHom b) x j).left = j.left ≫ (stabGroup b).left := by
  rw [read_left, stabilizerHom_hom, stabIncl_left_fst]

theorem output_injective (b : SchemeAction G Z) (x : T ⟶ Z) :
    Function.Injective (read (stabilizerHom b) x) := by
  intro j l he
  let a : T ≅ (Over.map Z.hom).obj (Over.mk x.left) := Over.isoMk (Iso.refl _) x.w
  apply (cancel_mono (stabIncl b)).mp
  apply (baseChangePointsEquiv Z.hom G (Over.mk x.left)).injective
  apply (cancel_epi a.hom).mp
  exact he

theorem sectionAt_input (x : T ⟶ Z) (j : Over.mk x.left ⟶ (source b χ ε).X) :
    sectionAt b χ ε f x (input b χ ε x j) (input_fixed _ _) =
      read (stabilizerHom b) x (j ≫ f.hom.hom) := by
  let l : Over.mk (x ≫ χ).left ⟶ (fibreGroup b ε).X :=
    baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left) j
  let p := totalPoint (J := fibreGroup b ε) (x ≫ χ) l
  have hi : incl p = input b χ ε x j := (read_fibre (x ≫ χ) l).symm
  have hp : param p = x ≫ χ := totalPoint_param _ _
  rw [sectionAt_eq_eval _ _ _ p hp hi]
  have hj : pullback.lift p.left x.left (show p.left ≫ (fibreGroup b ε).X.hom =
      x.left ≫ χ.left from congrArg Over.Hom.left hp) = j.left := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      change (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left) j).left = _
      rw [baseChangePointsEquiv_left]
    · rw [pullback.lift_snd]
      exact j.w.symm
  apply Over.OverMorphism.ext
  rw [output_left, Over.comp_left]
  exact congrArg (fun a => (a ≫ f.hom.hom.left) ≫ (stabGroup b).left) hj

theorem ext {f' : source b χ ε ⟶ stabilizerGroup b}
    (he : ∀ {R : Over S} (x : R ⟶ Z) (g : R ⟶ G.X)
      (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε),
      sectionAt b χ ε f x g hg = sectionAt b χ ε f' x g hg) : f = f' := by
  apply Grp.hom_ext
  let D := (source b χ ε).X
  let x := basePoint (Z := Z) D
  have h := he x (input b χ ε x (𝟙 D)) (input_fixed _ _)
  rw [sectionAt_input, sectionAt_input] at h
  have hh := output_injective b x h
  exact (cancel_epi (𝟙 D)).mp hh

end SectionPoint

theorem sectionAt_equivariant (he : IsEquivariantExtension b χ ε f)
    (x : T ⟶ Z) (t g : T ⟶ G.X) (ht : b.act t x ≫ χ = x ≫ χ)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
    (hg' : b.act g (b.act t x ≫ χ ≫ ε) = b.act t x ≫ χ ≫ ε) :
    sectionAt b χ ε f (b.act t x) g hg' = t * sectionAt b χ ε f x g hg * t⁻¹ := by
  have hh : b.act g ((x ≫ χ) ≫ ε) = (x ≫ χ) ≫ ε := by rw [Category.assoc, hg]
  let j := pack ε (x ≫ χ) g hh
  have hp : param j = x ≫ χ := pack_param _ _ _
  have hp' := hp.trans ht.symm
  have hi : incl j = g := pack_incl _ _ _
  rw [sectionAt_eq_eval _ _ _ j hp' hi, sectionAt_eq_eval x _ _ j hp hi]
  exact he t x j.left (congrArg Over.Hom.left hp) (congrArg Over.Hom.left hp')

theorem equivariant_of_sectionAt
    (he : ∀ {R : Over S} (x : R ⟶ Z) (t g : R ⟶ G.X)
      (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
      (hg' : b.act g (b.act t x ≫ χ ≫ ε) = b.act t x ≫ χ ≫ ε),
      sectionAt b χ ε f (b.act t x) g hg' = t * sectionAt b χ ε f x g hg * t⁻¹) :
    IsEquivariantExtension b χ ε f := by
  intro R t x j hj hj'
  let l : Over.mk (x ≫ χ).left ⟶ (fibreGroup b ε).X := Over.homMk j hj
  let p := totalPoint (J := fibreGroup b ε) (x ≫ χ) l
  have hp : param p = x ≫ χ := totalPoint_param _ _
  have hp' : param p = b.act t x ≫ χ := Over.OverMorphism.ext hj'
  have hg := SectionPoint.incl_fixed p
  have h := he x t (incl p) (by rw [← Category.assoc, ← hp, hg])
    (by rw [← Category.assoc, ← hp', hg])
  rw [sectionAt_eq_eval _ _ _ p hp' rfl, sectionAt_eq_eval x _ _ p hp rfl] at h
  exact h

end Langlands.GroupScheme.ActionStabilizer
