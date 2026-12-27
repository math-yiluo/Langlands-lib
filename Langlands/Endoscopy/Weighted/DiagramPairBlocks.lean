import Langlands.Endoscopy.Weighted.DiagramPairPinning

/-! # The reflection blocks for an ordered family of adjacent pairs -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words.Sections
open Nonstandard DiagramRootSymmetry Principal DiagramAmbient Matrix FoldedLift
open scoped Classical MatrixGroups

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  {w : a.AdjacentChamber h i} {p : C.WallPairs i.val}
  {J M N : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ M N} {K : Type} [Field K] {δ : Λ →* MulAut Kˣ}
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}
  {U : AbsoluteTorus Q Z Kˣ} {q : U.Cover} {d : p.InDatum Q}
  (hτ : U.τ = T.θ.indexEquiv ∨ U.τ = T.θ.indexEquiv.symm)
  {n m : Λ → J} {j : M →* J} {r : a.orientation.signs.Coordinates δ Z}
  {L : SignedAction Γ a.orientation.signs} {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ}
  {x : L.Words r j n m g v A₀ B₀} {I I' : Type} [Fintype I] [Fintype I']
  {s : x.Sections I I'} {V : Type*} [AddCommGroup V] [DistribMulAction J V] [DistribMulAction Λ V]
  (hs : ∀ t, δ h t = t)

/-- Matrix representatives when the inner lift is supported on the highest root. -/
structure CornerLift (s : x.Sections I I') (w : a.AdjacentChamber h i) (q : U.Cover)
    (d : p.InDatum Q) where
  φ : (C.highestLifts i.val → SL(3,K)) →* J
  matrix : (d.sc q).Matrices j φ
  c : C.highestLifts i.val → Kˣ
  outer : (s.words w).first h = φ (fun _ => longest K)
  inner : g * (s.words w).second h * (h • g)⁻¹ = φ (fun k => corner (rescale ![c k,1] (reflection K)))

def CornerLift.block (F : CornerLift s w q d) (l : Kˣ →* (C.highestLifts i.val → Kˣ))
    (hl : ∀ t, r.coroot i t = U.coroots (C.highestLifts i.val) (l t))
    (hm : l (-1) = fun _ => -1) : NegativeBlock (s.words w) h i (d.sc q) l :=
  s.negative w hs _ l (by intro t; rw [d.highest,hl]) hm F.φ F.matrix F.c F.outer F.inner

namespace PairPinning
variable [CharZero K] {F : PairPinning w q s V}

/-- Matrix representatives using the same two coefficients per pair
as in the vector fixed by the twisted point. -/
structure MatrixLift (F : PairPinning w q s V) (d : p.InDatum Q) where
  φ : (C.highestLifts i.val → SL(3,K)) →* J
  matrix : (d.sc q).Matrices j φ
  outer : (s.words w).first h = φ (fun _ => longest K)
  inner : g * (s.words w).second h * (h • g)⁻¹ = φ (fun k => rescale
    ![F.c (p.leg k false) * F.c (p.leg k true),F.c (p.leg k true),1] (pinned K (reflection K)))

namespace MatrixLift
variable (R : F.MatrixLift d)

include hb hτ R in
theorem parameter {B₁ : ReflectionBlock Z h (C.highestLifts i.val → Kˣ)}
    (e : U.Realizes B₁ (C.onHighest i.val U.τ (C.twist_restrict _ hτ))) :
    B₁.WordParameter j v ((s.words w).first h) (g * (s.words w).second h * (h • g)⁻¹) := by
  refine e.pair_parameter hb (F.coefficients hτ) p d.root ?_ R.φ ?_ R.outer R.inner
  · have aux (u : D.datum.Aut) (l m n : D.I) (e : D.datum.root l = D.datum.root m + D.datum.root n) :
        D.datum.root (u.indexEquiv l) = D.datum.root (u.indexEquiv m) + D.datum.root (u.indexEquiv n) := by
      have hu (k) : u.weightEquiv (D.datum.root k) = D.datum.root (u.indexEquiv k) :=
        u.toHom.root_weightMap_apply _ _ k
      rw [← hu,← hu,← hu,e,map_add]
    rcases hτ with ht|ht
    · rw [ht]; exact aux T.θ
    · rw [ht]; exact aux T.θ.symm
  · intro t
    rw [R.matrix.diagonal,d.highest]

variable {f : X ≃ₗ[ℤ] X} {f' : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f f')
  (hf : ∀ x, f x = x - ∑ k ∈ C.highestLifts i.val, (Q.coroot' k x) • Q.root k)
  (hg : ∀ y, f' y = y - ∑ k ∈ C.highestLifts i.val, (Q.root' k y) • Q.coroot k)
  (he : ∀ k b, f' (Q.coroot (p.leg k b)) = -Q.coroot (p.leg k (!b)))

/-- Build the positive block from the lattice action, with the root
coordinate evaluated on the norm of the primitive lifts. -/
def positive (z : Kˣ →* Kˣ)
    (hc : ∀ u, r.root i u = z (U.ad u (Multiplicative.ofAdd
      (∑ k ∈ C.lifts i.val, Q.rootSpanMem ℤ k))))
    {t : Kˣ} (ht : ∀ b, δ b t = t) : PositiveBlock (s.words w) h i (d.sc q) (d.ad q) t where
  action := d.action q (p.torusTwist hb hτ) ha he
  slice := d.slice_of_norm hb w q r ha hf hg hτ F.pulls hs z hc
  φ := R.φ
  matrix := R.matrix
  c := p.tuple F.c
  point := (p.torusTwist hb hτ).fixed d q (F.coefficients hτ)
  ambient := R.outer
  inner := R.inner
  constant := (p.torusTwist hb hτ).constant t
  reflect := d.reflect_value q ha hg
  folded := d.folded hb w q r hτ
  Z := V
  vector := F.vector hb d
  transport b hcomm hsign := ⟨F.transport hb d b hcomm hsign (ht b)⟩

end MatrixLift
end PairPinning
end Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words.Sections
