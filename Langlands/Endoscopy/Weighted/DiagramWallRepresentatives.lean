import Langlands.Endoscopy.Weighted.DiagramPairRepresentatives

/-! # Representatives for the three kinds of wall calculation -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry Principal DiagramAmbient Matrix FoldedLift
open scoped Classical MatrixGroups
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace WeylCup.SignedAction.Words.Sections
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  {w : a.AdjacentChamber h i} {p : C.WallPairs i.val}
  {J M N : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ M N} {K : Type} [Field K] {δ : Λ →* MulAut Kˣ}
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}
  {U : AbsoluteTorus Q Z Kˣ} {q : U.Cover} {d : p.InDatum Q}
  {n m : Λ → J} {j : M →* J} {r : a.orientation.signs.Coordinates δ Z}
  {L : SignedAction Γ a.orientation.signs} {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ}
  {x : L.Words r j n m g v A₀ B₀} {I I' : Type} [Fintype I] [Fintype I']
  {s : x.Sections I I'}


variable (hb : T.θ.indexEquiv '' D.simple = D.simple)
  (hτ : U.τ = T.θ.indexEquiv ∨ U.τ = T.θ.indexEquiv.symm)

/-- Pinning lines in the representation used to compare the two sections. -/
structure WallLines (s : x.Sections I I') (w : a.AdjacentChamber h i) (q : U.Cover) where
  space : Type
  [add : AddCommGroup space]
  [act : DistribMulAction J space]
  [gal : DistribMulAction Λ space]
  lines : PairPinning w q s space

attribute [instance] WallLines.add WallLines.act WallLines.gal

/-- Orthogonal rank-one embeddings and the simple lifts on both sides. -/
structure SingleRepresentatives (s : x.Sections I I') (w : a.AdjacentChamber h i) (q : U.Cover)
    extends WallLines s w q where
  φ : C.highestLifts i.val → SL(2,K) →* J
  comm : Pairwise fun k l => ∀ x y, Commute (φ k x) (φ l y)
  diagonal : ∀ k t, φ k (FoldedLift.diagonal t) = j (U.coroot k.val t)
  outer : s.p.Singles w 1 φ (fun _ => reflection K)
  inner : s.q.Singles w g φ (fun k => rescale ![lines.c k.val,1] (reflection K))

include hτ in
theorem SingleRepresentatives.parameter (R : SingleRepresentatives s w q)
    {B₁ : ReflectionBlock Z h (C.highestLifts i.val → Kˣ)}
    (e : U.Realizes B₁ (C.onHighest i.val U.τ (C.twist_restrict _ hτ)))
    (hm : ¬C.multiple i.val) :
    B₁.WordParameter j v ((s.words w).first h) (g * (s.words w).second h * (h • g)⁻¹) := by
  refine e.single_parameter (R.lines.coefficients hτ) hm (MonoidHom.noncommPiCoprod R.φ R.comm)
    (fun t => AbsoluteWord.Projected.diagonal R.φ R.comm j _ _ (fun k => R.diagonal k (t k)))
    ?_ (R.inner.product R.comm)
  have hn := R.outer.product R.comm
  rw [smul_one,inv_one,one_mul,mul_one] at hn
  exact hn

variable [CharZero K]

/-- The inner representative uses the coefficients of the pinning lines. -/
structure FoldedRepresentatives (s : x.Sections I I') (w : a.AdjacentChamber h i) (q : U.Cover)
    (p : C.WallPairs i.val) extends WallLines s w q where
  reps : PairRepresentatives s w U p
  inner : s.q.Singles w g reps.φ (fun k => rescale
    ![lines.c (p.leg k false) * lines.c (p.leg k true),lines.c (p.leg k true),1]
    (pinned K (reflection K)))

def FoldedRepresentatives.lift (R : FoldedRepresentatives s w q p) (d : p.InDatum Q) :
    R.lines.MatrixLift d := R.reps.matrixLift R.lines d R.inner

/-- The negative sign uses the highest-root embedding. -/
structure CornerRepresentatives (s : x.Sections I I') (w : a.AdjacentChamber h i)
    (U : AbsoluteTorus Q Z Kˣ) (p : C.WallPairs i.val) where
  reps : PairRepresentatives s w U p
  c : C.highestLifts i.val → Kˣ
  inner : s.q.Singles w g reps.φ (fun k => corner (rescale ![c k,1] (reflection K)))

def CornerRepresentatives.lift (R : CornerRepresentatives s w U p) (q : U.Cover) (d : p.InDatum Q) :
    CornerLift s w q d := R.reps.cornerLift q d R.c R.inner

/-- Only ask for representatives at the sign of the given point. -/
structure WallRepresentatives (s : x.Sections I I') (w : a.AdjacentChamber h i)
    (q : U.Cover) : Prop where
  single : ¬C.multiple i.val → r.root i v = 1 → Nonempty (SingleRepresentatives s w q)
  folded : ∀ p : C.WallPairs i.val, r.root i v = 1 → Nonempty (FoldedRepresentatives s w q p)
  corner : ∀ p : C.WallPairs i.val, r.root i v = -1 → Nonempty (CornerRepresentatives s w U p)

include hb hτ in
/-- A point parameter at sign one, including when the ambient lifts come in pairs. -/
theorem WallRepresentatives.parameter (R : WallRepresentatives s w q)
    {B₁ : ReflectionBlock Z h (C.highestLifts i.val → Kˣ)}
    (e : U.Realizes B₁ (C.onHighest i.val U.τ (C.twist_restrict _ hτ)))
    (hd : ∀ p : C.WallPairs i.val, p.InDatum Q) (hv : r.root i v = 1) :
    B₁.WordParameter j v ((s.words w).first h) (g * (s.words w).second h * (h • g)⁻¹) := by
  by_cases hm : C.multiple i.val
  · let p := WallPairs.ofMultiple hb hm
    obtain ⟨F⟩ := R.folded p hv
    exact (F.lift (hd p)).parameter hb hτ e
  · obtain ⟨F⟩ := R.single hm hv
    exact F.parameter hτ e hm

end WeylCup.SignedAction.Words.Sections
end Langlands.Endoscopy.Weighted
