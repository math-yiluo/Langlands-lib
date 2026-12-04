import Langlands.AbelianScheme.ComplexPeriodFamiliesStatement
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.AlgebraicGeometry.PointManifold.Analytic.PointCharts
import Langlands.Analysis.SubmersionAdaptedChart
import Langlands.Analysis.LocalGroupLawExponential

/-! # Local group laws of complex abelian families -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open Set Filter Topology
open _root_.AlgebraicGeometry
open scoped ContDiff CategoryTheory.MonObj

namespace Langlands.AbelianScheme.ComplexFamily

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

attribute [local instance] rationalSchemeTopology

variable {S : Over ComplexBase} (A : AbelianScheme S.left)

/-! ## The total space and its fibres -/

/-- The projection of the total space to the base, as a morphism over `ℂ`. -/
def proj : complexAbelianTotal A ⟶ S :=
  Over.homMk A.X.hom rfl

@[simp] theorem proj_left : (proj A).left = A.X.hom := rfl

/-- The zero section of the total space, as a morphism over `ℂ`. -/
def zeroSec : S ⟶ complexAbelianTotal A :=
  Over.homMk η[A.X].left (by
    change η[A.X].left ≫ A.X.hom ≫ S.hom = S.hom
    rw [← Category.assoc, Over.w η[A.X]]
    exact Category.id_comp _)

@[simp] theorem zeroSec_left : (zeroSec A).left = η[A.X].left := rfl

theorem zeroSec_proj : zeroSec A ≫ proj A = 𝟙 S := by
  apply Over.OverMorphism.ext
  change η[A.X].left ≫ A.X.hom = 𝟙 S.left
  exact Over.w η[A.X]

/-- The group law of the total space on pairs of points in the same fibre. -/
def mulTot : fiberProd (proj A) (proj A) ⟶ complexAbelianTotal A :=
  Over.homMk (show (fiberProd (proj A) (proj A)).left ⟶ (complexAbelianTotal A).left from
    μ[A.X].left) (by
    change μ[A.X].left ≫ A.X.hom ≫ S.hom = pullback.fst A.X.hom A.X.hom ≫ A.X.hom ≫ S.hom
    rw [← Category.assoc, Over.w μ[A.X]]
    simp only [Over.tensorObj_hom, Category.assoc])

/-- Multiplication by `n` on the total space. -/
def nsmulTot (n : ℕ) : complexAbelianTotal A ⟶ complexAbelianTotal A :=
  Over.homMk ((𝟙 A.X) ^ n).left (by
    change ((𝟙 A.X) ^ n).left ≫ A.X.hom ≫ S.hom = A.X.hom ≫ S.hom
    rw [← Category.assoc, Over.w ((𝟙 A.X) ^ n)])

variable (q : RationalPoint ℂ S)

/-- The inclusion of the fibre over `q` into the total space. -/
def fiberIncl : (complexAbelianFiber A q).X ⟶ complexAbelianTotal A :=
  Over.homMk (pullback.fst A.X.hom q.left) (by
    change pullback.fst A.X.hom q.left ≫ A.X.hom ≫ S.hom = pullback.snd A.X.hom q.left
    rw [pullback.condition_assoc]
    have hq : q.left ≫ S.hom = 𝟙 ComplexBase := Over.w q
    rw [hq]
    simp)

theorem fiberPoint_eq (x : ComplexPoints (complexAbelianFiber A q)) :
    complexAbelianFiberPoint A q x = x.toMul ≫ fiberIncl A q :=
  Over.OverMorphism.ext rfl

theorem fiberPoint_proj (x : ComplexPoints (complexAbelianFiber A q)) :
    complexAbelianFiberPoint A q x ≫ proj A = q := by
  apply Over.OverMorphism.ext
  change (x.toMul.left ≫ pullback.fst A.X.hom q.left) ≫ A.X.hom = q.left
  have hx : x.toMul.left ≫ pullback.snd A.X.hom q.left = 𝟙 ComplexBase := Over.w x.toMul
  rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
  simp

theorem fiberPoint_injective : Function.Injective (complexAbelianFiberPoint A q) := by
  intro x y hxy
  have h1 : x.toMul.left ≫ pullback.fst A.X.hom q.left =
      y.toMul.left ≫ pullback.fst A.X.hom q.left := congrArg CommaMorphism.left hxy
  have hx : x.toMul.left ≫ pullback.snd A.X.hom q.left = 𝟙 ComplexBase := Over.w x.toMul
  have hy : y.toMul.left ≫ pullback.snd A.X.hom q.left = 𝟙 ComplexBase := Over.w y.toMul
  have h : x.toMul = y.toMul :=
    Over.OverMorphism.ext (pullback.hom_ext h1 (hx.trans hy.symm))
  exact congrArg Additive.ofMul h

theorem exists_fiberPoint {z : RationalPoint ℂ (complexAbelianTotal A)} (hz : z ≫ proj A = q) :
    ∃ x, complexAbelianFiberPoint A q x = z := by
  have hz' : z.left ≫ A.X.hom = 𝟙 ComplexBase ≫ q.left := by
    rw [Category.id_comp]
    exact congrArg CommaMorphism.left hz
  let y : complexTest ⟶ (complexAbelianFiber A q).X :=
    Over.homMk (pullback.lift z.left (𝟙 ComplexBase) hz') (by
      change pullback.lift z.left (𝟙 ComplexBase) hz' ≫ pullback.snd A.X.hom q.left = 𝟙 _
      exact pullback.lift_snd _ _ _)
  refine ⟨Additive.ofMul y, Over.OverMorphism.ext ?_⟩
  change pullback.lift z.left (𝟙 ComplexBase) hz' ≫ pullback.fst A.X.hom q.left = z.left
  exact pullback.lift_fst _ _ _

/-- The point of the fibre over `q` given by a point of the total space; `0` if the point does
not lie over `q`. -/
def toFiber (z : RationalPoint ℂ (complexAbelianTotal A)) :
    ComplexPoints (complexAbelianFiber A q) := by
  classical
  exact if h : ∃ x, complexAbelianFiberPoint A q x = z then h.choose else 0

theorem fiberPoint_toFiber {z : RationalPoint ℂ (complexAbelianTotal A)} (hz : z ≫ proj A = q) :
    complexAbelianFiberPoint A q (toFiber A q z) = z := by
  have h := exists_fiberPoint A q hz
  simp only [toFiber, h, ↓reduceDIte]
  exact h.choose_spec

theorem toFiber_fiberPoint (x : ComplexPoints (complexAbelianFiber A q)) :
    toFiber A q (complexAbelianFiberPoint A q x) = x :=
  fiberPoint_injective A q (fiberPoint_toFiber A q (fiberPoint_proj A q x))

/-- The fibre points as points of `A` with values in the base change of the test scheme. -/
def toBase (x : ComplexPoints (complexAbelianFiber A q)) :
    (Over.map q.left).obj complexTest ⟶ A.X :=
  GroupScheme.baseChangePointsEquiv q.left A.toGrp complexTest x.toMul

theorem toBase_left (x : ComplexPoints (complexAbelianFiber A q)) :
    (toBase A q x).left = (complexAbelianFiberPoint A q x).left := rfl

theorem toBase_add (x y : ComplexPoints (complexAbelianFiber A q)) :
    toBase A q (x + y) = toBase A q x * toBase A q y :=
  (GroupScheme.baseChangePointsEquiv q.left A.toGrp complexTest).map_mul x.toMul y.toMul

theorem toBase_zero : toBase A q 0 = 1 :=
  (GroupScheme.baseChangePointsEquiv q.left A.toGrp complexTest).map_one

theorem toBase_nsmul (n : ℕ) (x : ComplexPoints (complexAbelianFiber A q)) :
    toBase A q (n • x) = toBase A q x ^ n :=
  (GroupScheme.baseChangePointsEquiv q.left A.toGrp complexTest).toMonoidHom.map_pow x.toMul n

theorem fiberPoint_add (x y : ComplexPoints (complexAbelianFiber A q)) :
    complexAbelianFiberPoint A q (x + y) =
      fiberPair (complexAbelianFiberPoint A q x) (complexAbelianFiberPoint A q y)
        (by rw [fiberPoint_proj, fiberPoint_proj]) ≫ mulTot A := by
  apply Over.OverMorphism.ext
  rw [← toBase_left, toBase_add, Hom.mul_def, Over.comp_left, Over.comp_left]
  congr 1

theorem fiberPoint_zero :
    complexAbelianFiberPoint A q 0 = q ≫ zeroSec A := by
  apply Over.OverMorphism.ext
  rw [← toBase_left, toBase_zero, Hom.one_def, Over.comp_left, Over.comp_left]
  rfl

theorem fiberPoint_nsmul (n : ℕ) (x : ComplexPoints (complexAbelianFiber A q)) :
    complexAbelianFiberPoint A q (n • x) = complexAbelianFiberPoint A q x ≫ nsmulTot A n := by
  apply Over.OverMorphism.ext
  rw [← toBase_left, toBase_nsmul]
  have h : toBase A q x ^ n = toBase A q x ≫ (𝟙 A.X) ^ n := by
    rw [MonObj.comp_pow, Category.comp_id]
  rw [h, Over.comp_left, Over.comp_left]
  rfl

theorem toFiber_proj_zeroSec : toFiber A q (q ≫ zeroSec A) = 0 := by
  rw [← fiberPoint_zero, toFiber_fiberPoint]

theorem continuous_fiberPoint :
    Continuous[complexPointTopology (complexAbelianFiber A q),
      rationalSchemeTopology ℂ (complexAbelianTotal A)] (complexAbelianFiberPoint A q) := by
  have h := continuous_rationalSchemePointMap ℂ (fiberIncl A q)
  have he : complexAbelianFiberPoint A q =
      (fun y : RationalPoint ℂ (complexAbelianFiber A q).X => y ≫ fiberIncl A q) ∘
        Additive.toMul := by
    funext x
    exact fiberPoint_eq A q x
  rw [he]
  exact h.comp (continuous_id (X := RationalPoint ℂ (complexAbelianFiber A q).X))


/-! ## Adapted coordinates near the zero point of a fibre -/

section Analytic

open Langlands.Analysis.AdaptedChart Langlands.Analysis.LocalGroupLaw

variable (p : RationalPoint ℂ S)

/-- Regular charts of the base at `p` and of the total space at the zero point over `p`. -/
structure ChartData where
  /-- The dimension of the base chart. -/
  m : ℕ
  /-- The dimension of the total space chart. -/
  n : ℕ
  /-- The chart of the base. -/
  cS : PointChart S m
  /-- The chart of the total space. -/
  cA : PointChart (complexAbelianTotal A) n
  memS : p ∈ cS.source
  memA : p ≫ zeroSec A ∈ cA.source

theorem nonempty_chartData [Smooth S.hom] : Nonempty (ChartData A p) := by
  obtain ⟨m, cS, hS⟩ := exists_pointChart p
  have : Smooth (complexAbelianTotal A).hom := by
    change Smooth (A.X.hom ≫ S.hom)
    infer_instance
  obtain ⟨n, cA, hA⟩ := exists_pointChart (p ≫ zeroSec A)
  exact ⟨⟨m, n, cS, cA, hS, hA⟩⟩

namespace ChartData

variable {A p} (D : ChartData A p)

/-- The projection in chart coordinates. -/
def f (z : Fin D.n → ℂ) : Fin D.m → ℂ := D.cS.toCoord (D.cA.ofCoord z ≫ proj A)

/-- The zero section in chart coordinates. -/
def sec (s : Fin D.m → ℂ) : Fin D.n → ℂ := D.cA.toCoord (D.cS.ofCoord s ≫ zeroSec A)

/-- The coordinates of `p`. -/
def s₀ : Fin D.m → ℂ := D.cS.toCoord p

theorem ofCoord_s₀ : D.cS.ofCoord D.s₀ = p := D.cS.ofCoord_toCoord D.memS

theorem s₀_mem_target : D.s₀ ∈ D.cS.chart.homeomorph.target := D.cS.toCoord_mem_target D.memS

theorem eventually_mem_targetS : ∀ᶠ s in 𝓝 D.s₀, s ∈ D.cS.chart.homeomorph.target :=
  D.cS.chart.homeomorph.open_target.mem_nhds D.s₀_mem_target

theorem sec_s₀ : D.sec D.s₀ = D.cA.toCoord (p ≫ zeroSec A) := by
  rw [sec, ofCoord_s₀]

theorem sec_s₀_mem_target : D.sec D.s₀ ∈ D.cA.chart.homeomorph.target := by
  rw [sec_s₀]
  exact D.cA.toCoord_mem_target D.memA

theorem ofCoord_sec_s₀ : D.cA.ofCoord (D.sec D.s₀) = p ≫ zeroSec A := by
  rw [sec_s₀]
  exact D.cA.ofCoord_toCoord D.memA

theorem regularC2At_zeroSec :
    RegularC2At (fun s => D.cS.ofCoord s ≫ zeroSec A) D.s₀ :=
  (D.cS.regularC2At_ofCoord D.s₀_mem_target).comp_hom (zeroSec A)

theorem eventually_zeroSec_mem :
    ∀ᶠ s in 𝓝 D.s₀, D.cS.ofCoord s ≫ zeroSec A ∈ D.cA.source := by
  refine D.regularC2At_zeroSec.continuousAt.preimage_mem_nhds ?_
  rw [ofCoord_s₀]
  exact D.cA.isOpen_source.mem_nhds D.memA

theorem sub : SectionedSubmersion D.f D.sec D.s₀ where
  contDiffAt_map := by
    have h1 := (D.cA.regularC2At_ofCoord D.sec_s₀_mem_target).comp_hom (proj A)
    have h2 : D.cA.ofCoord (D.sec D.s₀) ≫ proj A ∈ D.cS.source := by
      rw [ofCoord_sec_s₀, Category.assoc, zeroSec_proj, Category.comp_id]
      exact D.memS
    exact h1.contDiffAt_toCoord D.cS h2
  contDiffAt_section := by
    have h2 : D.cS.ofCoord D.s₀ ≫ zeroSec A ∈ D.cA.source := by
      rw [ofCoord_s₀]
      exact D.memA
    exact D.regularC2At_zeroSec.contDiffAt_toCoord D.cA h2
  section_eq := by
    filter_upwards [D.eventually_mem_targetS, D.eventually_zeroSec_mem] with s hs hz
    change D.cS.toCoord (D.cA.ofCoord (D.cA.toCoord (D.cS.ofCoord s ≫ zeroSec A)) ≫ proj A) = s
    rw [D.cA.ofCoord_toCoord hz, Category.assoc, zeroSec_proj, Category.comp_id,
      D.cS.toCoord_ofCoord hs]

/-- The fibre direction of the adapted chart. -/
abbrev K : Submodule ℂ (Fin D.n → ℂ) := fiberSpace D.f D.sec D.s₀

/-- The point of the total space with adapted coordinates `x`. -/
def Pt (x : (Fin D.m → ℂ) × D.K) : RationalPoint ℂ (complexAbelianTotal A) :=
  D.cA.ofCoord (D.sub.chart.symm x)

/-- The adapted coordinates of a point of the total space. -/
def crd (z : RationalPoint ℂ (complexAbelianTotal A)) : (Fin D.m → ℂ) × D.K :=
  D.sub.chart (D.cA.toCoord z)

/-- The point of the fibre over `q` with fibre coordinate `a`. -/
def pt (q : RationalPoint ℂ S) (a : D.K) : ComplexPoints (complexAbelianFiber A q) :=
  toFiber A q (D.Pt (D.cS.toCoord q, a))

/-- The image in the total space of the sum of the fibre points with coordinates `t.2.1` and
`t.2.2` over the base point with coordinates `t.1`. -/
def sumPt (t : (Fin D.m → ℂ) × D.K × D.K) : RationalPoint ℂ (complexAbelianTotal A) :=
  complexAbelianFiberPoint A (D.cS.ofCoord t.1)
    (D.pt (D.cS.ofCoord t.1) t.2.1 + D.pt (D.cS.ofCoord t.1) t.2.2)

/-- The group law of the fibres in adapted coordinates. -/
def law (s : Fin D.m → ℂ) (a b : D.K) : D.K := (D.crd (D.sumPt (s, a, b))).2

theorem Pt_center : D.Pt (D.s₀, 0) = p ≫ zeroSec A := by
  rw [Pt, D.sub.chart_symm_center, ofCoord_sec_s₀]

theorem regularC2At_Pt : RegularC2At D.Pt (D.s₀, 0) := by
  have h1 := D.cA.regularC2At_ofCoord D.sec_s₀_mem_target
  rw [← D.sub.chart_symm_center] at h1
  exact h1.comp_contDiffAt D.sub.contDiffAt_chart_symm

theorem eventually_Pt_proj :
    ∀ᶠ x in 𝓝 (D.s₀, (0 : D.K)), D.Pt x ≫ proj A = D.cS.ofCoord x.1 := by
  have hc : ContinuousAt (fun x => D.Pt x ≫ proj A) (D.s₀, 0) :=
    (D.regularC2At_Pt.comp_hom (proj A)).continuousAt
  have hmem : ∀ᶠ x in 𝓝 (D.s₀, (0 : D.K)), D.Pt x ≫ proj A ∈ D.cS.source := by
    refine hc.preimage_mem_nhds ?_
    rw [D.Pt_center, Category.assoc, zeroSec_proj, Category.comp_id]
    exact D.cS.isOpen_source.mem_nhds D.memS
  filter_upwards [hmem, D.sub.eventually_map_chart_symm] with x hx hf
  exact (D.cS.ofCoord_toCoord hx).symm.trans (congrArg D.cS.ofCoord hf)

theorem eventually_Pt_zero :
    ∀ᶠ s in 𝓝 D.s₀, D.Pt (s, 0) = D.cS.ofCoord s ≫ zeroSec A := by
  filter_upwards [D.sub.eventually_chart_symm_zero, D.eventually_zeroSec_mem] with s hs hz
  change D.cA.ofCoord (D.sub.chart.symm (s, 0)) = _
  rw [hs]
  exact D.cA.ofCoord_toCoord hz

theorem tendsto_toCoord_zero :
    Tendsto D.cA.toCoord (𝓝 (p ≫ zeroSec A)) (𝓝 (D.sec D.s₀)) := by
  rw [D.sec_s₀]
  exact D.cA.continuousAt_toCoord D.memA

theorem eventually_Pt_crd : ∀ᶠ z in 𝓝 (p ≫ zeroSec A), D.Pt (D.crd z) = z := by
  filter_upwards [D.tendsto_toCoord_zero.eventually D.sub.eventually_chart_symm_chart,
    D.cA.isOpen_source.mem_nhds D.memA] with z hz hzs
  change D.cA.ofCoord (D.sub.chart.symm (D.sub.chart (D.cA.toCoord z))) = z
  rw [hz]
  exact D.cA.ofCoord_toCoord hzs

theorem crd_fst {z : RationalPoint ℂ (complexAbelianTotal A)} (hz : z ∈ D.cA.source) :
    (D.crd z).1 = D.cS.toCoord (z ≫ proj A) := by
  change D.cS.toCoord (D.cA.ofCoord (D.cA.toCoord z) ≫ proj A) = _
  rw [D.cA.ofCoord_toCoord hz]

theorem tendsto_chart_symm :
    Tendsto D.sub.chart.symm (𝓝 (D.s₀, (0 : D.K))) (𝓝 (D.sec D.s₀)) := by
  have := D.sub.continuousAt_chart_symm.tendsto
  rwa [D.sub.chart_symm_center] at this

theorem eventually_crd_Pt : ∀ᶠ x in 𝓝 (D.s₀, (0 : D.K)), D.crd (D.Pt x) = x := by
  have h1 : ∀ᶠ x in 𝓝 (D.s₀, (0 : D.K)), D.sub.chart.symm x ∈ D.cA.chart.homeomorph.target :=
    D.tendsto_chart_symm.eventually_mem
      (D.cA.chart.homeomorph.open_target.mem_nhds D.sec_s₀_mem_target)
  filter_upwards [h1, D.sub.eventually_chart_chart_symm] with x hx hx'
  change D.sub.chart (D.cA.toCoord (D.cA.ofCoord (D.sub.chart.symm x))) = x
  rw [D.cA.toCoord_ofCoord hx, hx']

theorem eventually_fst_mem_targetS {Y : Type*} [TopologicalSpace Y] (y : Y) :
    ∀ᶠ x : (Fin D.m → ℂ) × Y in 𝓝 (D.s₀, y), x.1 ∈ D.cS.chart.homeomorph.target :=
  (continuous_fst.tendsto (D.s₀, y)).eventually_mem
    (D.cS.chart.homeomorph.open_target.mem_nhds D.s₀_mem_target)

theorem eventually_fiberPoint_pt : ∀ᶠ x : (Fin D.m → ℂ) × D.K in 𝓝 (D.s₀, 0),
    complexAbelianFiberPoint A (D.cS.ofCoord x.1) (D.pt (D.cS.ofCoord x.1) x.2) = D.Pt x := by
  filter_upwards [D.eventually_fst_mem_targetS (0 : D.K), D.eventually_Pt_proj] with x hx hproj
  change complexAbelianFiberPoint A _
    (toFiber A _ (D.Pt (D.cS.toCoord (D.cS.ofCoord x.1), x.2))) = D.Pt x
  rw [D.cS.toCoord_ofCoord hx]
  exact fiberPoint_toFiber A _ hproj

theorem eventually_pt_zero : ∀ᶠ s in 𝓝 D.s₀, D.pt (D.cS.ofCoord s) 0 = 0 := by
  filter_upwards [D.eventually_mem_targetS, D.eventually_Pt_zero] with s hs h0
  change toFiber A _ (D.Pt (D.cS.toCoord (D.cS.ofCoord s), 0)) = 0
  rw [D.cS.toCoord_ofCoord hs, h0]
  exact toFiber_proj_zeroSec A _

theorem sumPt_proj (t : (Fin D.m → ℂ) × D.K × D.K) :
    D.sumPt t ≫ proj A = D.cS.ofCoord t.1 :=
  fiberPoint_proj A _ _

theorem sumPt_center : D.sumPt (D.s₀, 0, 0) = p ≫ zeroSec A := by
  have h0 : D.pt (D.cS.ofCoord D.s₀) 0 = 0 := D.eventually_pt_zero.self_of_nhds
  change complexAbelianFiberPoint A (D.cS.ofCoord D.s₀)
    (D.pt (D.cS.ofCoord D.s₀) 0 + D.pt (D.cS.ofCoord D.s₀) 0) = _
  rw [h0, add_zero, fiberPoint_zero, D.ofCoord_s₀]

/-- The fibre point with adapted coordinates `x`, as a point of the total space. -/
def fpt (x : (Fin D.m → ℂ) × D.K) : RationalPoint ℂ (complexAbelianTotal A) :=
  complexAbelianFiberPoint A (D.cS.ofCoord x.1) (D.pt (D.cS.ofCoord x.1) x.2)

theorem fpt_proj (x : (Fin D.m → ℂ) × D.K) : D.fpt x ≫ proj A = D.cS.ofCoord x.1 :=
  fiberPoint_proj A _ _

theorem eventually_fpt_eq : ∀ᶠ x : (Fin D.m → ℂ) × D.K in 𝓝 (D.s₀, 0), D.fpt x = D.Pt x :=
  D.eventually_fiberPoint_pt.mono fun _ hx => hx

theorem regularC2At_fpt : RegularC2At D.fpt (D.s₀, 0) :=
  D.regularC2At_Pt.congr (D.eventually_fiberPoint_pt.mono fun _ hx => hx.symm)

theorem fpt_proj_eq (t : (Fin D.m → ℂ) × D.K × D.K) :
    D.fpt (t.1, t.2.1) ≫ proj A = D.fpt (t.1, t.2.2) ≫ proj A := by
  rw [fpt_proj, fpt_proj]

theorem sumPt_eq (t : (Fin D.m → ℂ) × D.K × D.K) :
    D.sumPt t = fiberPair (D.fpt (t.1, t.2.1)) (D.fpt (t.1, t.2.2)) (D.fpt_proj_eq t) ≫ mulTot A :=
  fiberPoint_add A _ _ _

theorem regularC2At_fpt_fst :
    RegularC2At (fun t : (Fin D.m → ℂ) × D.K × D.K => D.fpt (t.1, t.2.1)) (D.s₀, 0, 0) :=
  D.regularC2At_fpt.comp_contDiffAt (g := fun t : (Fin D.m → ℂ) × D.K × D.K => (t.1, t.2.1))
    (contDiff_fst.prodMk contDiff_snd.fst).contDiffAt

theorem regularC2At_fpt_snd :
    RegularC2At (fun t : (Fin D.m → ℂ) × D.K × D.K => D.fpt (t.1, t.2.2)) (D.s₀, 0, 0) :=
  D.regularC2At_fpt.comp_contDiffAt (g := fun t : (Fin D.m → ℂ) × D.K × D.K => (t.1, t.2.2))
    (contDiff_fst.prodMk contDiff_snd.snd).contDiffAt

variable [IsSeparated S.hom]

theorem regularC2At_fiberPair :
    RegularC2At (fun t : (Fin D.m → ℂ) × D.K × D.K =>
      fiberPair (D.fpt (t.1, t.2.1)) (D.fpt (t.1, t.2.2)) (D.fpt_proj_eq t)) (D.s₀, 0, 0) :=
  RegularC2At.fiberPair D.regularC2At_fpt_fst D.regularC2At_fpt_snd
    (Eventually.of_forall fun t => ⟨D.fpt_proj_eq t, rfl⟩)

theorem regularC2At_sumPt : RegularC2At D.sumPt (D.s₀, 0, 0) :=
  (D.regularC2At_fiberPair.comp_hom (mulTot A)).congr
    (Eventually.of_forall fun t => (D.sumPt_eq t).symm)

theorem contDiffAt_law :
    ContDiffAt ℂ 2 (fun t : (Fin D.m → ℂ) × D.K × D.K => D.law t.1 t.2.1 t.2.2) (D.s₀, 0, 0) := by
  have h1 : ContDiffAt ℂ 2 (fun t => D.cA.toCoord (D.sumPt t)) (D.s₀, 0, 0) :=
    D.regularC2At_sumPt.contDiffAt_toCoord D.cA (by rw [D.sumPt_center]; exact D.memA)
  have h2 : ContDiffAt ℂ 2 D.sub.chart (D.cA.toCoord (D.sumPt (D.s₀, 0, 0))) := by
    rw [D.sumPt_center, ← D.sec_s₀]
    exact D.sub.contDiffAt_toChart
  exact contDiffAt_snd.comp _ (h2.comp (D.s₀, 0, 0) h1)

theorem tendsto_sumPt : Tendsto D.sumPt (𝓝 (D.s₀, 0, 0)) (𝓝 (p ≫ zeroSec A)) := by
  have := D.regularC2At_sumPt.continuousAt.tendsto
  rwa [D.sumPt_center] at this

theorem eventually_pt_law : ∀ᶠ t : (Fin D.m → ℂ) × D.K × D.K in 𝓝 (D.s₀, 0, 0),
    D.pt (D.cS.ofCoord t.1) (D.law t.1 t.2.1 t.2.2) =
      D.pt (D.cS.ofCoord t.1) t.2.1 + D.pt (D.cS.ofCoord t.1) t.2.2 := by
  filter_upwards [D.tendsto_sumPt.eventually D.eventually_Pt_crd,
    D.tendsto_sumPt.eventually_mem (D.cA.isOpen_source.mem_nhds D.memA),
    D.eventually_fst_mem_targetS ((0 : D.K), (0 : D.K))] with t ht1 ht2 ht3
  have hfst : (D.crd (D.sumPt t)).1 = t.1 := by
    rw [D.crd_fst ht2, sumPt_proj, D.cS.toCoord_ofCoord ht3]
  have hcrd : D.crd (D.sumPt t) = (t.1, D.law t.1 t.2.1 t.2.2) := Prod.ext hfst rfl
  change toFiber A _ (D.Pt (D.cS.toCoord (D.cS.ofCoord t.1), D.law t.1 t.2.1 t.2.2)) = _
  rw [D.cS.toCoord_ofCoord ht3, ← hcrd, ht1]
  exact toFiber_fiberPoint A _ _

theorem isLocalCommGroupLaw : IsLocalCommGroupLaw D.law D.s₀ where
  contDiffAt := D.contDiffAt_law
  mul_zero := by
    have h0 : ∀ᶠ x : (Fin D.m → ℂ) × D.K in 𝓝 (D.s₀, 0), D.pt (D.cS.ofCoord x.1) 0 = 0 :=
      (continuous_fst.tendsto ((D.s₀, (0 : D.K)))).eventually D.eventually_pt_zero
    filter_upwards [h0, D.eventually_fiberPoint_pt, D.eventually_crd_Pt] with x hx0 hx1 hx2
    change (D.crd (complexAbelianFiberPoint A (D.cS.ofCoord x.1)
      (D.pt (D.cS.ofCoord x.1) x.2 + D.pt (D.cS.ofCoord x.1) 0))).2 = x.2
    rw [hx0, add_zero, hx1, hx2]
  comm := Eventually.of_forall fun t => by
    change (D.crd (complexAbelianFiberPoint A (D.cS.ofCoord t.1)
      (D.pt (D.cS.ofCoord t.1) t.2.1 + D.pt (D.cS.ofCoord t.1) t.2.2))).2 =
      (D.crd (complexAbelianFiberPoint A (D.cS.ofCoord t.1)
        (D.pt (D.cS.ofCoord t.1) t.2.2 + D.pt (D.cS.ofCoord t.1) t.2.1))).2
    rw [add_comm]
  assoc := by
    have hA : Tendsto (fun t : (Fin D.m → ℂ) × D.K × D.K × D.K => (t.1, t.2.1, t.2.2.1))
        (𝓝 (D.s₀, 0, 0, 0)) (𝓝 (D.s₀, 0, 0)) :=
      (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)).tendsto' _ _ rfl
    have hB : Tendsto (fun t : (Fin D.m → ℂ) × D.K × D.K × D.K => (t.1, t.2.2.1, t.2.2.2))
        (𝓝 (D.s₀, 0, 0, 0)) (𝓝 (D.s₀, 0, 0)) :=
      (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd)).tendsto'
        _ _ rfl
    filter_upwards [hA.eventually D.eventually_pt_law, hB.eventually D.eventually_pt_law]
      with t h1 h2
    change (D.crd (complexAbelianFiberPoint A (D.cS.ofCoord t.1)
      (D.pt (D.cS.ofCoord t.1) (D.law t.1 t.2.1 t.2.2.1) + D.pt (D.cS.ofCoord t.1) t.2.2.2))).2 =
      (D.crd (complexAbelianFiberPoint A (D.cS.ofCoord t.1)
        (D.pt (D.cS.ofCoord t.1) t.2.1 + D.pt (D.cS.ofCoord t.1) (D.law t.1 t.2.2.1 t.2.2.2)))).2
    rw [h1, h2, add_assoc]

end ChartData

end Analytic

end Langlands.AbelianScheme.ComplexFamily
