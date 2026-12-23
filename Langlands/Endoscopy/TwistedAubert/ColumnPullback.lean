import Langlands.Endoscopy.TwistedAubert.ColumnScalar
import Langlands.Endoscopy.TwistedGL.PinnedPullbackProof
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages

/-! # Evaluation at the identity under pinned reversal -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear NormalizedIntertwining TwistedGL
universe u v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n : ℕ}
local instance topology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance topRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing E.canonicalTopologicalData

namespace ZeroParameter

variable {B C : BlockShape n} (π : Blocks.{u,v} E.canonicalTopologicalData B)
    (τ : Blocks.{u,v} E.canonicalTopologicalData C)

/-- Equivalence of two factors after transport along an equality of ranks. -/
def Related {a b : ℕ} (h : b = a) (U : SmoothRep.{0,u,v} ℂ (GeneralLinear b E.Carrier))
    (A : SmoothRep.{0,u,v} ℂ (GeneralLinear a E.Carrier)) : Prop := by
  subst b
  exact Nonempty (U.representation.Equiv A.representation)

set_option maxHeartbeats 1000000 in
theorem compare (h : B = C) (s : Fin B.length → ℂ) (hs : s = 0)
    (e : ∀ i, ∃ a : B.size i = C.size (Fin.cast (congrArg BlockShape.length h) i),
      Related (E := E) a (π i) (τ (Fin.cast (congrArg BlockShape.length h) i))) :
    letI := E.canonicalTopologicalData.topology
    ∃ f : (induced E.canonicalTopologicalData B π s).representation.Equiv
        (induced E.canonicalTopologicalData C τ 0).representation,
    ∀ x : induced E.canonicalTopologicalData B π s,
      inducedEval (T := E.canonicalTopologicalData) (B := C) (π := τ) (s := 0)
        (f.toLinearEquiv x) 1 = 0 ↔
      inducedEval (T := E.canonicalTopologicalData) (B := B) (π := π) (s := s) x 1 = 0 := by
  let := E.canonicalTopologicalData.topology
  subst C s
  have h' (i : Fin B.length) : Nonempty ((π i).representation.Equiv (τ i).representation) := by
    obtain ⟨a,ha⟩ := e i
    exact ha
  let f := fun i => ((zeroTwistEquiv E.canonicalTopologicalData π i).trans (h' i).some).trans
    (zeroTwistEquiv E.canonicalTopologicalData τ i).symm
  refine ⟨E.canonicalTopologicalData.normalizedProductInducedEquiv B f, fun x => ?_⟩
  let t := PiTensorProduct.congr fun i => (f i).toLinearEquiv
  change t (inducedEval (T := E.canonicalTopologicalData) (B := B) (π := π) (s := 0) x 1) = 0 ↔
    inducedEval (T := E.canonicalTopologicalData) (B := B) (π := π) (s := 0) x 1 = 0
  exact t.map_eq_zero_iff

variable {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

set_option maxHeartbeats 1000000 in
theorem block {a b : ℕ} (A : SupercuspidalRep.{u,v} (F := E.Carrier) (n := a))
    (U : SupercuspidalRep.{u,v} (F := E.Carrier) (n := b)) (h : b = a)
    (e : let W : SupercuspidalRep.{u,v} (F := E.Carrier) (n := a) := h ▸ U
         Nonempty (W.obj.representation.Equiv
          (A.obj.representation.comp (glTwist c a hc).toMonoidHom))) :
    Related (E := E) h (SmoothRep.pullback (glTwistContinuous c b hc hcont) U.obj) A.obj := by
  subst b
  unfold Related
  obtain ⟨f⟩ := e
  refine ⟨Representation.Equiv.mk f.toLinearEquiv ?_⟩
  intro g
  ext x
  have ht := Representation.IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap
    (glTwist c a hc g) x
  change f (U.obj.representation (glTwist c a hc g) x) =
    A.obj.representation (glTwist c a hc (glTwist c a hc g)) (f x) at ht
  rw [glTwist_glTwist] at ht
  exact ht

end ZeroParameter

namespace GLComplex.Columns
open Aubert.ActualCutComplex
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)
    {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

/-- The actual cuspidal inducing data viewed as smooth blocks. -/
abbrev blocks : Blocks.{u,max u v} E.canonicalTopologicalData L.shape := fun i => (L.A i).obj

set_option maxHeartbeats 1200000 in
def zeroChart : Y.A.representation.Equiv
    (NormalizedIntertwining.induced E.canonicalTopologicalData L.shape L.blocks 0).representation :=
  L.equiv.trans (E.canonicalTopologicalData.normalizedProductInducedEquiv L.shape
    (fun i => (zeroTwistEquiv E.canonicalTopologicalData L.blocks i).symm))

set_option maxHeartbeats 1200000 in
theorem zeroChart_eval (x : Y.A) : inducedEval (L.zeroChart.toLinearEquiv x) 1 = L.value x 1 := by
  change PiTensorProduct.map (fun i => (LinearEquiv.refl ℂ
    (L.blocks i : Type (max u v))).toLinearMap) (L.value x 1) = L.value x 1
  rw [show (fun i => (LinearEquiv.refl ℂ (L.blocks i : Type (max u v))).toLinearMap) =
    fun i => LinearMap.id from rfl, PiTensorProduct.map_id]
  rfl

set_option maxHeartbeats 1200000 in
theorem zeroChart_symm (x : NormalizedIntertwining.induced E.canonicalTopologicalData
    L.shape L.blocks 0) : L.value (L.zeroChart.symm x) 1 = inducedEval x 1 := by
  rw [← L.zeroChart_eval]
  change inducedEval (L.zeroChart.toLinearEquiv (L.zeroChart.toLinearEquiv.symm x)) 1 = _
  rw [LinearEquiv.apply_symm_apply]

/-- The blockwise duality used in the pinned comparison. -/
def PairedBy (σ : Equiv.Perm (Fin L.shape.length)) : Prop :=
  ∀ i, ∃ h : (L.ρ (σ i)).rank = (L.ρ i).rank,
    let A : SupercuspidalRep.{u,max u v} (F := E.Carrier) (n := (L.ρ i).rank) :=
      h ▸ L.A (σ i)
    Nonempty (A.obj.representation.Equiv
      ((L.A i).obj.representation.comp (glTwist c (L.ρ i).rank hc).toMonoidHom))

set_option maxHeartbeats 1200000 in
include hcont in
theorem reversed_equiv (hB : L.shape.reverse = L.shape) (h : L.PairedBy c hc Fin.revPerm) :
    ∃ e : Representation.Equiv (Y.A.representation.comp (glTwist c n hc).toMonoidHom)
      Y.A.representation, ∀ x, L.value (e x) 1 = 0 ↔ L.value x 1 = 0 := by
  obtain ⟨P⟩ := (pinnedPullback E c hc hcont L.shape L.blocks 0).1
  let τ := thetaBlocks E c hc hcont L.shape L.blocks
  have hs : thetaParameter (0 : Fin L.shape.length → ℂ) = 0 := by
    funext i
    simp [thetaParameter]
  obtain ⟨f,hf⟩ := ZeroParameter.compare τ L.blocks hB _ hs (by
    intro i
    obtain ⟨a,ha⟩ := h i
    exact ⟨a,ZeroParameter.block c hc hcont (L.A i) (L.A i.rev) a ha⟩)
  let e₀ := CuspidalSupport.equivComp L.zeroChart (glTwist c n hc).toMonoidHom
  refine ⟨((e₀.trans P.equiv).trans f).trans L.zeroChart.symm, fun x => ?_⟩
  change L.value (L.zeroChart.symm (f.toLinearEquiv
    (P.equiv.toLinearEquiv (L.zeroChart.toLinearEquiv x)))) 1 = 0 ↔ _
  rw [L.zeroChart_symm]
  refine (hf (P.equiv.toLinearEquiv (L.zeroChart.toLinearEquiv x))).trans ?_
  have he := P.eval (L.zeroChart.toLinearEquiv x) 1
  rw [map_one, L.zeroChart_eval] at he
  refine (iff_of_eq (congrArg (· = 0) he)).trans ?_
  exact (thetaTensor E c hc hcont L.shape L.blocks).map_eq_zero_iff

variable {r : ℕ} {P : PairSizes n r} {σ : Equiv.Perm (Fin L.shape.length)}
    (pairs : ColumnOrbits L.shape σ P)

include hcont in
theorem kernel_of_reversal (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (ho : pairs.OutsideIn) (ht : pairs.t ≤ 1) (h : L.PairedBy c hc σ) :
    Nonempty L.KernelModel := by
  have hσ := ColumnOrbits.OutsideIn.reverses pairs ho ht
  have hB := pairs.symmetric_of_reversal hσ
  rw [hσ] at h
  have he := L.reversed_equiv c hc hcont hB h
  rw [← hp] at he
  obtain ⟨e,hk⟩ := he
  exact ⟨e,hk⟩

include L in
theorem pinned_square (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    {N : Subgroup (GeneralLinear n E.Carrier)} {χ : N →* ℂˣ}
    (h : Y.FixesFunctional N χ) : Function.Involutive Y.T := by
  apply L.square hn _ h
  intro g
  change Y.θ.toMulEquiv (Y.θ.toMulEquiv g) = g
  rw [hp,glTwist_glTwist]

set_option maxHeartbeats 1200000 in
include hcont in
/-- With at most one fixed column, the given dualities and Whittaker normalization
already imply exchange on the support filtration of each stable Jacquet module. -/
theorem exchange_of_paired (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    {N : Subgroup (GeneralLinear n E.Carrier)} {χ : N →* ℂˣ}
    (hw : Y.FixesFunctional N χ) (ho : pairs.OutsideIn) (ht : pairs.t ≤ 1)
    (h : L.PairedBy c hc σ) {s : Cuts n}
    (O : SupportOrder E.canonicalTopologicalData L.shape (Aubert.ActualCutComplex.shape s))
    (hs : reflect s = s) :
    SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs) := by
  obtain ⟨M⟩ := L.kernel_of_reversal c hc hcont pairs hp ho ht h
  exact L.exchange_of_reversal O pairs c hc hs ho ht hp (L.pinned_square c hc hn hp hw)
    (M.value_zero hn)

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
