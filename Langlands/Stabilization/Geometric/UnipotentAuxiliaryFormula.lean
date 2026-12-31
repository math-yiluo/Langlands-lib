import Langlands.Stabilization.Geometric.UnipotentAuxiliaryPairs

/-! # Transport of normalized factors under a weighted auxiliary pullback -/

noncomputable section
open Filter Topology Function
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.TransferSetup.WeightedPullback

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    {T T' : TransferSetup R ζ} {m : T'.aux.Map T.aux}
    (L : WeightedPullback m) (hs : Realization.Auxiliary.StronglyRegularStatement (F := F))

local notation "U" => T'.withSource T.sourceLevels

variable (E : TransferData T) (Y : TransferData (T'.withSource T.sourceLevels))
    (hw : ∀ b : (T'.withSource T.sourceLevels).BasePoint, (∏ᶠ v, L.multiplier v (b.atPlace v)) = 1)

/-- The source orbital data are those of the original setup. The auxiliary
target supplies the stable orbital data and the representatives. -/
def pullData : TransferData (U) where
  exceptional := E.exceptional ∪ Y.exceptional
  good := GoodOutside.mono (U) Y.good Finset.subset_union_right
  ordinary := E.ordinary
  stable := Y.stable
  sourceGood p hp := E.sourceGood p (fun h => hp (Finset.mem_union_left _ h))
  targetGood p hp := Y.targetGood p (fun h => hp (Finset.mem_union_right _ h))
  factors v := pullbackFactors hs m v (E.factors v) (L.scalar v)
    (fun q => (L.χ v q.val.2.val).ne_zero)
  classes := Y.classes

theorem value_pullData (v : Place F) (x : (U).Pair v) :
    (L.pullData hs E Y).value v x = L.multiplier v x * E.value v (projectPair hs m v x) := by
  apply Units.ext
  rfl

/-- The relative factor changes by a quotient of two multipliers.
The global pairing is evaluated at the projection of the base point. -/
def pullFormula (P : T.ProductFormula) : (U).ProductFormula where
  relative v x y := L.multiplier v x / L.multiplier v y *
    P.relative v (projectPair hs m v x) (projectPair hs m v y)
  cocycle v x y z := by
    rw [P.cocycle v _ (projectPair hs m v y) _,mul_mul_mul_comm
      (L.multiplier v x / L.multiplier v y) _ (L.multiplier v y / L.multiplier v z),
      div_mul_div_cancel]
  finite x b := ((L.finite_multiplier Y x).div (L.finite_multiplier Y b.toAdelicPair)).mul
    (P.finite (projectAdelic hs m x) (projectBase hs m b))
  pairing b := P.pairing (projectBase hs m b)
  formula b c := by
    have hc := L.finite_multiplier Y c.toAdelicPair
    have hb := L.finite_multiplier Y b.toAdelicPair
    have hp := P.finite (projectBase hs m c).toAdelicPair (projectBase hs m b)
    change (∏ᶠ v, (L.multiplier v (c.atPlace v) / L.multiplier v (b.atPlace v)) *
      P.relative v ((projectBase hs m c).atPlace v) ((projectBase hs m b).atPlace v)) = _
    rw [finprod_mul_distrib (hc.fun_div hb) hp,finprod_div_distrib hc hb,hw c,hw b,
      div_self',one_mul,P.formula]
  canonical v x := L.multiplier v x * P.canonical v (projectPair hs m v x)
  hyperspecial := P.hyperspecial
  canonical_relative v hv x y := by
    rw [P.canonical_relative v hv _ (projectPair hs m v y),
      mul_mul_mul_comm (L.multiplier v x / L.multiplier v y) _ (L.multiplier v y),
      div_mul_cancel]
  canonical_finite x := by
    refine ((L.finite_multiplier Y x).union (P.canonical_finite (projectAdelic hs m x))).subset ?_
    rintro v ⟨hv,he⟩
    by_cases ht : L.multiplier v (x.atPlace v) = 1
    · right
      refine ⟨hv,fun hz => he ?_⟩
      change L.multiplier v (x.atPlace v) * P.canonical v ((projectAdelic hs m x).atPlace v) = 1
      rw [ht,one_mul]
      exact hz
    exact Or.inl ht

variable {E} {P : T.ProductFormula}

include hw in
theorem pull_normalization (b : (U).BasePoint)
    (hn : E.Normalization P (projectBase hs m b)) :
    (L.pullData hs E Y).Normalization (L.pullFormula hs Y hw P) b := by
  have hu : ∀ v ∉ S.ramified, (L.pullData hs E Y).value v (b.atPlace v) =
      (L.pullFormula hs Y hw P).canonical v (b.atPlace v) := by
    intro v hv
    rw [value_pullData,hn.value_eq_canonical hv]
    rfl
  refine ⟨?_,hu,?_⟩
  · intro v x
    rw [value_pullData,value_pullData,hn.compare]
    change L.multiplier v x * (_ * _) =
      (L.multiplier v x / L.multiplier v (b.atPlace v) * _) *
        (L.multiplier v (b.atPlace v) * _)
    rw [mul_mul_mul_comm (L.multiplier v x / L.multiplier v (b.atPlace v)) _
      (L.multiplier v (b.atPlace v)), div_mul_cancel]
    rfl
  · let f := fun v => (L.pullData hs E Y).value v (b.atPlace v)
    have he : f = fun v => L.multiplier v (b.atPlace v) * E.value v ((projectBase hs m b).atPlace v) :=
      funext fun v => L.value_pullData hs E Y v (b.atPlace v)
    have hf := L.finite_multiplier Y b.toAdelicPair
    have hg := hn.finite (projectBase hs m b).toAdelicPair
    have hf' : HasFiniteMulSupport f := he.symm ▸ hf.fun_mul hg
    have ht : (∏ᶠ v, f v) = ((L.pullFormula hs Y hw P).pairing b)⁻¹ := by
      rw [he,finprod_mul_distrib hf hg,hw b,one_mul,hn.base]
      rfl
    have ho : (∏ᶠ v ∈ S.ramifiedᶜ, f v) =
        ∏ᶠ v ∈ S.ramifiedᶜ, (L.pullFormula hs Y hw P).canonical v (b.atPlace v) :=
      finprod_mem_congr rfl hu
    have hsplit := finprod_mem_inter_mul_sdiff' (f := f) (s := Set.univ) S.ramified
      (by rw [Set.univ_inter]; exact hf')
    have hc : (Set.univ \ S.ramified) = S.ramifiedᶜ := by ext v; simp
    rw [Set.univ_inter,hc,finprod_mem_univ,ht,ho] at hsplit
    exact eq_mul_inv_of_mul_eq hsplit

end Langlands.Endoscopy.Global.TransferSetup.WeightedPullback

open CategoryTheory Langlands.GroupScheme
namespace Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached.Hom.Cocenter

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    {pair : GlobalTorusPairingFamily F S.W} {C A : R.QuasiSplitAuxiliary}
    {P : Attached pair C} {Q : Attached pair A} {h : Hom P Q}
    {e : Z.Z.toGrp ⟶ S.twist.star.G}
    {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
    {U : Side P ζ J} {U' : Side Q ζ J} (L : h.Cocenter) (s : TransferLevels S.G)
    (k : h.CentralMap U.central U'.central U.projection U'.projection)
    {M : S.WeilModel} (hn : M.Normalized pair) (H : L.Analytic s U U')
    (hs : Realization.Auxiliary.StronglyRegularStatement (F := F))
    (Y : TransferData (U.setup s))

/-- Transport with the inverse automorphic character of the change of embedding. -/
def auxiliaryFormula (p : (U'.setup s).ProductFormula) : (U.setup s).ProductFormula :=
  (L.weighted s k hn H).pullFormula hs Y (L.finprod_baseWeight s k hn H Y) p

variable {E : TransferData (U'.setup s)} {p : (U'.setup s).ProductFormula}

theorem auxiliary_normalization (b : (U.setup s).BasePoint)
    (hl : E.Normalization p (TransferSetup.projectBase
      (T := U'.setup s) (T' := U.setup s) hs h.toMap b)) :
    ((L.weighted s k hn H).pullData hs E Y).Normalization
      (L.auxiliaryFormula s k hn H hs Y p) b :=
  (L.weighted s k hn H).pull_normalization hs Y (L.finprod_baseWeight s k hn H Y) b hl

end Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached.Hom.Cocenter
