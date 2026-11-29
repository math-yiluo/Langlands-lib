import Langlands.Global.AdelicNormOneProjectionSmooth
import Langlands.Global.AdelicLeviCenterTransferReduction
import Langlands.Algebra.SignedCartanCasimir

/-! # The norm-one retraction on the archimedean enveloping center -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

section CentralFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [Group M] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [LieGroup I ∞ M]

set_option maxHeartbeats 1800000 in
/-- The differential of a smooth homomorphism into the group centre has central image
in the real Lie algebra. -/
theorem groupHomTangent_lie_eq_zero_of_commute (c : M →* M) (hc : ContMDiff I I ∞ c)
    (hcomm : ∀ x y, Commute (c x) y) (X Y : GroupLieAlgebra I M) :
    ⁅groupHomTangent I I c X, Y⁆ = 0 := by
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let J := I.prod I
  let L := GroupLieAlgebra J (M × M)
  let f : M × M →* M :=
    { toFun := fun a => c a.1 * a.2
      map_one' := by simp
      map_mul' := fun a b => by
        change c (a.1 * b.1) * (a.2 * b.2) = _
        rw [map_mul]
        exact (hcomm b.1 a.2).mul_mul_mul_comm _ _ }
  have hf : ContMDiff J I ∞ f := (hc.comp contMDiff_fst).mul contMDiff_snd
  have hsep (W : GroupLieAlgebra I M) :
      (∀ f : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → mvfderiv I f 1 W = 0) → W = 0 :=
    eq_zero_of_forall_mvfderiv_eq_zero I 1 W
  let v : L := (X, 0)
  let w : L := (0, Y)
  have hfst (z : L) : groupHomTangent J I (MonoidHom.fst M M) z = z.1 := by
    unfold groupHomTangent
    rw [show (⇑(MonoidHom.fst M M)) = Prod.fst from rfl, mfderiv_fst]
    rfl
  have hsnd (z : L) : groupHomTangent J I (MonoidHom.snd M M) z = z.2 := by
    unfold groupHomTangent
    rw [show (⇑(MonoidHom.snd M M)) = Prod.snd from rfl, mfderiv_snd]
    rfl
  have hbr : ⁅v, w⁆ = 0 := by
    apply Prod.ext
    · have h := groupHomTangent_lie_of_separating J I (MonoidHom.fst M M) contMDiff_fst hsep v w
      rw [hfst, hfst, hfst] at h
      change (⁅v, w⁆ : L).1 = ⁅X, (0 : GroupLieAlgebra I M)⁆ at h
      exact h.trans (lie_zero (M := GroupLieAlgebra I M) X)
    · have h := groupHomTangent_lie_of_separating J I (MonoidHom.snd M M) contMDiff_snd hsep v w
      rw [hsnd, hsnd, hsnd] at h
      change (⁅v, w⁆ : L).2 = ⁅(0 : GroupLieAlgebra I M), Y⁆ at h
      exact h.trans (zero_lie Y)
  have hDeriv (a b : GroupLieAlgebra I M) :
      groupHomTangent J I f (a, b) = groupHomTangent I I c a + b := by
    have h := mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I)
      (p := ((1 : M), (1 : M))) (v := (a, b)) (hf.mdifferentiableAt (by simp))
    change (mfderiv J I f (1, 1) (a, b) : E) =
      (mfderiv I I (fun x => c x * 1) 1 a : E) + mfderiv I I (fun y => c 1 * y) 1 b at h
    rw [show (fun x => c x * 1) = ⇑c from funext fun x => mul_one _,
      show (fun y => c 1 * y) = id from funext fun y => by rw [map_one, one_mul, id_eq],
      mfderiv_id] at h
    exact h
  have h := groupHomTangent_lie_of_separating J I f hf hsep v w
  rw [hbr, map_zero] at h
  change 0 = ⁅groupHomTangent J I f (X, 0), groupHomTangent J I f (0, Y)⁆ at h
  simpa only [hDeriv, map_zero, add_zero, zero_add] using h.symm

set_option maxHeartbeats 1300000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
/-- Differentiating two smooth factors of the identity gives the identity as the sum
of their differentials. -/
theorem groupHomTangent_add_of_mul_eq_id (c p : M →* M) (hc : ContMDiff I I ∞ c)
    (hp : ContMDiff I I ∞ p) (hprod : ∀ x, c x * p x = x) (X : GroupLieAlgebra I M) :
    groupHomTangent I I c X + groupHomTangent I I p X = X := by
  let m (x : M × M) := x.1 * x.2
  let f (x : M) := (c x, p x)
  have hm : ContMDiff (I.prod I) I ∞ m := contMDiff_mul I ∞
  have hf : ContMDiff I (I.prod I) ∞ f := hc.prodMk hp
  have h := mfderiv_comp (1 : M) (hm.mdifferentiableAt (x := f 1) (by simp))
    (hf.mdifferentiableAt (by simp))
  have hId : m ∘ f = id := funext hprod
  rw [hId, mfderiv_id, show f 1 = (1, 1) by simp [f],
    mfderiv_prodMk (hc.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))] at h
  have hX := DFunLike.congr_fun h X
  change X = mfderiv (I.prod I) I m (1, 1)
    (groupHomTangent I I c X, groupHomTangent I I p X) at hX
  rw [mfderiv_prod_eq_add_apply (hm.mdifferentiableAt (by simp))] at hX
  change X = mfderiv I I (fun x => x * 1) 1 (groupHomTangent I I c X) +
    mfderiv I I (fun x => 1 * x) 1 (groupHomTangent I I p X) at hX
  rw [show (fun x : M => x * 1) = id from funext mul_one,
    show (fun x : M => 1 * x) = id from funext one_mul, mfderiv_id] at hX
  exact hX.symm

end CentralFactor

end Langlands.Geometry.Manifold

namespace Langlands.Global.PositiveRealTorus

open Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold
  Langlands.Algebra.ComplexLieExtension Langlands.Algebra.UniversalEnveloping
  Langlands.Algebra.SignedCartanCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  {r : ℕ} (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift.{u} (Fin r)))
  (hc : IsCentral i) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "M" => InfiniteAdelicGroupPoints F G
local notation "V" => InfinitePlotSmoothFunctions F G
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "E" => AdelicEnvelopingAlgebra F G hsmooth
local notation "proj" => infiniteNormOneProjection F G T i hi e hc
local notation "cent" => infinitePositiveFactor F G T i hi e

/-- Pull plot-smooth functions back by the actual infinite norm-one projection. -/
def plotSmoothNormOneProjection : V →ₗ[ℂ] V := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  have hp : ContMDiff I I ∞ proj := contMDiff_infiniteNormOneProjection F G T i hi e hc hsmooth
  refine { toFun := fun f => ⟨f.val ∘ proj, ?_⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
    (((isPlotSmooth_iff_contMDiff F G hsmooth _).mp f.property).comp hp)

/-- Pullback by the actual infinite norm-one projection intertwines the center action
through one algebra endomorphism of the original enveloping center. -/
def NormOneProjectionEnvelopingCenterStatement (hcalc : AdelicDifferentialCommutator F G hsmooth) : Prop :=
  ∃ θ : Z →ₐ[ℂ] Z, ∀ (z : Z) (f : V),
    let P := plotSmoothNormOneProjection F G T i hi e hc hsmooth
    plotSmoothCenterAction F G hsmooth hcalc z (P f) =
      P (plotSmoothCenterAction F G hsmooth hcalc (θ z) f)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem normOneProjectionEnvelopingCenter (hcalc : AdelicDifferentialCommutator F G hsmooth) :
    NormOneProjectionEnvelopingCenterStatement F G T i hi e hc hsmooth hcalc := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let L := GroupLieAlgebra I M
  have hp : ContMDiff I I ∞ proj := contMDiff_infiniteNormOneProjection F G T i hi e hc hsmooth
  have hs : ContMDiff I I ∞ cent := contMDiff_infinitePositiveFactor F G T i hi e hsmooth
  let p : L →ₗ⁅ℝ⁆ L :=
    { (groupHomTangent I I proj).toLinearMap with
      map_lie' := fun {x y} => groupHomTangent_lie_of_separating I I proj hp
        (fun W => eq_zero_of_forall_mvfderiv_eq_zero I 1 W) x y }
  let c (X : L) : L := groupHomTangent I I cent X
  have hsum (X : L) : c X + p X = X :=
    groupHomTangent_add_of_mul_eq_id I cent proj hs hp
      (infinitePositiveFactor_mul_infiniteNormOneProjection F G T i hi e hc) X
  have hcent (X Y : L) : ⁅c X, Y⁆ = 0 :=
    groupHomTangent_lie_eq_zero_of_commute I cent hs (commute_infinitePositiveFactor F G T i hi e hc) X Y
  let U : E →ₐ[ℂ] E := UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (extendLieHom p))
  have hU (X : L) : U (realGenerator X) = realGenerator (p X) := by
    change U (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) = _
    rw [show U = UniversalEnvelopingAlgebra.lift ℂ
        ((UniversalEnvelopingAlgebra.ι ℂ).comp (extendLieHom p)) from rfl,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, extendLieHom_tmul]
    rfl
  have hcGen (X : L) : realGenerator (c X) ∈ Subalgebra.center ℂ E := by
    apply mem_center_of_commute_real
    intro Y
    rw [← sub_eq_zero, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
      ← lie_skew, hcent, neg_zero, map_zero]
  have hcenter (z : Z) : U z.val ∈ Subalgebra.center ℂ E := by
    apply mem_center_of_commute_real
    intro X
    have hg : realGenerator X = realGenerator (c X) + realGenerator (p X) := by
      rw [← map_add, hsum]
    have h₁ := (Subalgebra.mem_center_iff.mp (hcGen X)) (U z.val)
    have h₂ := congrArg U ((Subalgebra.mem_center_iff.mp z.property) (realGenerator X))
    rw [map_mul, map_mul, hU] at h₂
    rw [hg, add_mul, mul_add, h₁, h₂]
  let θ : Z →ₐ[ℂ] Z := (U.comp (Subalgebra.center ℂ E).val).codRestrict _ hcenter
  let P := plotSmoothNormOneProjection F G T i hi e hc hsmooth
  let act := plotSmoothEnvelopingAction F G hsmooth hcalc
  have hintertwine (z : E) : P ∘ₗ act (U z) = act z ∘ₗ P := by
    refine intertwine_of_ι (act.comp U) act P (fun w => ?_) z
    have hUι (w : ℂ ⊗[ℝ] L) : U (UniversalEnvelopingAlgebra.ι ℂ w) =
        UniversalEnvelopingAlgebra.ι ℂ (extendLieHom p w) :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ w
    rw [AlgHom.comp_apply, hUι, plotSmoothEnvelopingAction_generator,
      plotSmoothEnvelopingAction_generator]
    induction w using TensorProduct.inductionOn with
    | tmul a X =>
      rw [extendLieHom_tmul, complexPlotSmoothLieAction_tmul, complexPlotSmoothLieAction_tmul]
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change a * groupDirectionalValue I (p X) f.val (proj x) =
        a * groupDirectionalValue I X (fun x => f.val (proj x)) x
      rw [groupDirectionalValue_comp_hom I I proj hp X
        ((isPlotSmooth_iff_contMDiff F G hsmooth f.val).mp f.property)]
      rfl
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  refine ⟨θ, fun z f => ?_⟩
  exact (LinearMap.congr_fun (hintertwine z.val) f).symm

end Langlands.Global.PositiveRealTorus
