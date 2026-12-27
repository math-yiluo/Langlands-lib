import Langlands.Endoscopy.Weighted.DiagramPinningLines

/-! # Pinning data on the absolute lifts of a multipliable wall -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry WeylCup Principal DiagramAmbient
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  (w : a.AdjacentChamber h i)
  {J M N : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ M N} {K : Type} [Field K] {δ : Λ →* MulAut Kˣ}
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}
  {U : AbsoluteTorus Q Z Kˣ} (q : U.Cover)
  (hτ : U.τ = T.θ.indexEquiv ∨ U.τ = T.θ.indexEquiv.symm)

omit [Fintype D.I] in
include w in
theorem DiagramRootSymmetry.AdjacentChamber.keeps (b : Λ) (hcomm : b * h = h * b)
    (hs : (a.orientation.signs.reorient w.signs).neg b i = false) :
    i.val.val.comp (a.act b) = i.val.val := by
  have he : a.orientation.signs.back b i = i :=
    (a.orientation.signs.reorient w.signs).back_central h i w.single w.back hcomm
  have hr := a.back b i
  simp only [RootSigns.reorient,he,w.unchanged,Bool.false_xor,Bool.xor_false] at hs
  rw [he,hs] at hr
  exact hr.symm

/-- Either convention for the twist acts on the two columns. -/
def DiagramAmbient.WallPairs.torusTwist {r₀ : Roots C} (p : C.WallPairs r₀)
    (hτ : U.τ = T.θ.indexEquiv ∨ U.τ = T.θ.indexEquiv.symm) : p.Twist U.τ Kˣ := by
  apply p.twist hb U.τ (C.twist_restrict _ hτ)
  have e (u : D.datum.Aut) (x y z : D.I) (h : D.datum.root x = D.datum.root y + D.datum.root z) :
      D.datum.root (u.indexEquiv x) = D.datum.root (u.indexEquiv y) + D.datum.root (u.indexEquiv z) := by
    have hu (j) : u.weightEquiv (D.datum.root j) = D.datum.root (u.indexEquiv j) :=
      u.toHom.root_weightMap_apply _ _ j
    rw [← hu,← hu,← hu,h,map_add]
  rcases hτ with ht|ht
  · rw [ht]; exact e T.θ
  · rw [ht]; exact e T.θ.symm

namespace WeylCup.SignedAction.Words.Sections
variable {n m : Λ → J} {j : M →* J} {r : a.orientation.signs.Coordinates δ Z}
  {L : SignedAction Γ a.orientation.signs} {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ}
  {x : L.Words r j n m g v A₀ B₀} {I I' : Type} [Fintype I] [Fintype I']
  (s : x.Sections I I') (V : Type*) [AddCommGroup V] [DistribMulAction J V] [DistribMulAction Λ V]

/-- Absolute simple lines, their torus and normalizer actions, and the
inner vector carried into their sum by the change of embedding. -/
structure PairPinning (w : a.AdjacentChamber h i) (q : U.Cover) (s : x.Sections I I')
    (V : Type*) [AddCommGroup V] [DistribMulAction J V] [DistribMulAction Λ V] where
  pull : Λ → Equiv.Perm D.I
  restrict : ∀ b k, diagramRestriction C (pull b k) = (diagramRestriction C k).comp (a.act b)
  values : ∀ b k t, U.root k (Z.act₁ b t) = δ b (U.root (pull b k) t)
  line : D.I → K →+ V
  ind : ∀ f : D.I → K, (∑ k ∈ C.lifts i.val, line k (f k)) = 0 → ∀ k ∈ C.lifts i.val, f k = 0
  weight : ∀ u k, k ∈ C.lifts i.val → ∀ t, j u • line k t = line k ((U.root k (q.π u) : K) * t)
  mixed : ∀ b : Λ, ∀ l : J, ∀ y : V, b • (l • y) = (b • l) • (b • y)
  outer : ∀ b, ∀ k ∈ C.lifts i.val, pull b k ∈ C.lifts i.val → ∀ t : Kˣ,
    (s.words w).first b • b • line (pull b k) t = line k (δ b t)
  y : V
  c : D.I → Kˣ
  carried : g • y = ∑ k ∈ C.lifts i.val, line k (c k)
  inner : ∀ b, i.val.val.comp (a.act b) = i.val.val → (s.words w).second b • b • y = y
  twist : V →+ V
  onLine : ∀ k ∈ C.lifts i.val, ∀ t, twist (line (U.τ k) t) = line k ((U.root k v : K) * t)
  fixed : twist (g • y) = g • y

namespace PairPinning
variable {w q s V} (F : PairPinning w q s V) {p : C.WallPairs i.val} (d : p.InDatum Q)

include F in
theorem pulls : WallPairs.InDatum.Pulls a U δ :=
  fun b k => ⟨F.pull b k,F.restrict b k,F.values b k⟩

include hτ in
theorem coefficients : U.FixedCoefficients (C.lifts i.val) v F.c := by
  refine AbsoluteTorus.coefficients_of_fixed_sum F.line F.ind ?_ F.twist F.onLine ?_
  · intro k
    rw [C.mem_lifts,C.mem_lifts,C.twist_restrict _ hτ]
  · rw [← F.carried,F.fixed]

def vector : (d.sc q).PinnedVector j V := d.pinnedVector hb F.line q F.weight F.ind

def perm (b : Λ) (he : i.val.val.comp (a.act b) = i.val.val) : Equiv.Perm (C.lifts i.val) :=
  (F.pull b).subtypeEquiv fun k => by
    change k ∈ C.lifts i.val ↔ F.pull b k ∈ C.lifts i.val
    rw [C.mem_lifts,C.mem_lifts,F.restrict]
    constructor
    · intro e
      rw [e,he]
    · intro e
      ext y
      have hu : a.act b (a.act b⁻¹ y) = y := by
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
      rw [← he] at e
      simpa only [LinearMap.comp_apply,hu] using DFunLike.congr_fun e (a.act b⁻¹ y)

def transport {z : Kˣ} (b : Λ) (hcomm : b * h = h * b)
    (hs : (a.orientation.signs.reorient w.signs).neg b i = false) (hz : δ b z = z) :
    Adjacent.Transport (F.vector hb d) Z b g ((s.words w).first b) ((s.words w).second b)
      (p.tuple F.c) (fun _ => z) := by
  have he := w.keeps b hcomm hs
  let σ := F.perm b he
  refine s.transport w (F.vector hb d) (F.mixed b) (p.onColumns hb σ (δ b)) ?_
    (p.onColumns_constant hb σ _ hz) (fun u => d.vectorSum_smul hb F.line q F.weight u _)
    F.y ?_ (F.inner b he)
  · exact p.vectorSum_transport hb F.line σ (δ b) (fun k => F.outer b k.val k.property (σ k).property)
  · exact F.carried.trans (p.vectorSum_tuple hb F.line F.c).symm

end PairPinning
end WeylCup.SignedAction.Words.Sections
end Langlands.Endoscopy.Weighted
