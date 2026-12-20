import Langlands.Endoscopy.CoTempered.LocalTower
import Langlands.Endoscopy.Classification.MultiplicativeActionStatement
import Langlands.Endoscopy.ECR.DeterminantTests

/-! # Realizing a stage of the maximal reduction on packet support -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open scoped Classical

universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K}

/-- A common realization of the block catalog over the given coefficient field. -/
structure PacketCoordinates (B : PacketTable.{u,v,w,i,g,r,o} K) where
  base : Key K
  E : Type u
  [fieldE : Field E]
  [topE : TopologicalSpace E]
  [ringE : IsTopologicalRing E]
  conj : ConjugationData base.G.Weil
  simple : ∀ b, (matrixObject (B.block base.G base.field_eq b).val).IsIrreducible
  faithful : Function.Injective (fun b =>
    (⟨B.C.dim b, aClassOf (B.block base.G base.field_eq b)⟩ :
      Σ d, AClass nonarchimedean base.G.Weil d))

namespace PacketCoordinates
variable (A : PacketCoordinates B)

def blocks : Blocks.{u,v,w} where
  C := B.C
  E := A.E
  fieldE := A.fieldE
  topE := A.topE
  ringE := A.ringE
  W := A.base.G.Weil
  conj := A.conj
  rep := B.block A.base.G A.base.field_eq
  simple := A.simple
  faithful := A.faithful

/-- Data at one co-tempered parameter, with the component on the group of points. -/
structure Row (x : Key K) where
  co : ∀ b ∈ (B.P x).blocks, TemperedA (swapRep (A.blocks.rep b))
  component : (B.group x).X →* Multiplicative (ZMod 2)
  correct : ∀ g, (component g).toAdd = B.S.component (B.P x).group g
  even : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z (B.P x).I) = 0

variable {A}

/-- The occurrence set and pairing are unchanged. Only the type of labels shrinks. -/
abbrev Row.level (L : A.Row x) : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks where
  param := B.P x
  co := L.co
  G := (B.group x).X
  component := L.component
  connected h := by
    ext g
    change (L.component g).toAdd = 0
    rw [L.correct]
    exact ite_eq_left (B.Y.connected _ h g)
  Irr := (B.packet x).Support
  packet := { Occ := (B.packet x).Occ, label := (B.packet x).toSupport,
              pairing := (B.packet x).pairing }
  model c := (B.group x).model c.val
  simple c := c.val.val.exists_eq.choose_spec.choose
  even := L.even

variable (R : D.Operators) (p : B.Presentation x) (N : p.Counts)
    (L : A.Row p.residual) (M : A.Row x)

/-- Restrict the induction data to the finite support on both sides. -/
def counts : InductionData.{_,_,_,_,_,_,o} L.level.packet M.level.packet where
  Summand c := N.Summand c.val
  label c b := ⟨N.label c.val b, by
    obtain ⟨d, hd⟩ := c.property
    exact (show ∀ c' (e : (B.packet p.residual).label d = c') (b' : N.Summand c'),
      N.label c' b' ∈ (B.packet x).Support from by
        rintro _ rfl b'
        exact ⟨N.matchOcc ⟨d,b'⟩, N.preserves _⟩) c.val hd b⟩
  matchOcc := N.matchOcc
  preserves j := Subtype.ext (N.preserves j)

set_option maxHeartbeats 950000 in
/-- Analytic data at one parabolic. The action must agree on every word with
both factors of the actual self-intertwiner composed in their given order. -/
structure Action where
  smooth : ∀ c, IsSmooth ((R.linear.inducing p c).comp (R.model p).project)
  act : ∀ c : p.Class, p.Normalizer →* Module.End ℂ (R.Space p c)
  agree : ∀ c z, (R.selfMap p z c).toLinearMap = act c (p.word z)

variable {R p} (T : Action R p)

/-- The specific normalized induction, after inflation to the parabolic. -/
abbrev Action.ind (c : p.Class) : Inducing.{g,r} (B.group x).X where
  P := (R.model p).P
  half := (R.model p).half
  levi := SmoothRep.of _ (T.smooth c)

/-- The outer element is used only on a component of odd determinant. -/
structure LiftData (L : A.Row p.residual) (M : A.Row x) (T : Action R p) where
  epsilon : (R.model p).P
  square : epsilon * epsilon = 1
  outside : ∀ b, Presentation.Outer (S := L.level) b →
    (M.component (epsilon : (B.group x).X)).toAdd = 1

variable {L M T} (J : LiftData L M T)

def LiftData.shift (b : (B.P p.residual).family.Full) : (R.model p).P :=
  if Presentation.Outer (S := L.level) b then J.epsilon else 1

/-- Shift the representative on the right by the chosen element in the Levi.
At the unit Weyl element this yields the two factors in the residual identity. -/
def LiftData.extension (c : p.Class) (n : p.Normalizer) :
    (T.ind c).levi ≃ₗ[ℂ] (T.ind c).levi :=
  let ρ := (T.ind c).levi.representation
  let e : (T.ind c).P := J.shift n.1.toAdd
  let U : (T.ind c).levi ≃ₗ[ℂ] (T.ind c).levi :=
    { toLinearMap := ρ e
      invFun := ρ e⁻¹
      left_inv := fun v => by
        change ρ e⁻¹ (ρ e v) = v
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun v => by
        change ρ e (ρ e⁻¹ v) = v
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
  U.trans (R.extension p n.2 n.1.toAdd c).toLinearEquiv

set_option maxHeartbeats 1200000 in
/-- The inverse shift on section values, before extension. -/
def LiftData.raw (c : p.Class) (n : p.Normalizer) :
    (T.ind c).Sec →ₗ[ℂ] ((B.group x).X → (T.ind c).levi) where
  toFun f g := (T.ind c).levi.representation (J.shift n.1.toAdd)⁻¹
    ((R.normalized p n.2 c f).1.1 g)
  map_add' f f' := by
    funext g
    rw [map_add]
    exact map_add _ _ _
  map_smul' z f := by
    funext g
    rw [map_smul]
    exact map_smul ((T.ind c).levi.representation (J.shift n.1.toAdd)⁻¹) z
      ((R.normalized p n.2 c f).1.1 g)

private theorem uniqueSum {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {I : Type*} [Fintype I] {U : I → Type*}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] {τ : ∀ j, Representation ℂ G (U j)}
    (F : Summands ρ τ) (v : V) : ∃! w : ∀ j, U j, ∑ j, F.inc j (w j) = v := by
  refine ⟨fun j => F.proj j v, F.total _, ?_⟩
  intro w hw
  funext j
  rw [← hw, map_sum, Finset.sum_eq_single j]
  · exact (F.retract _ _).symm
  · exact fun k _ hk => F.orthogonal j k (Ne.symm hk) _
  · simp

set_option maxHeartbeats 1500000 in
private theorem LiftData.eval (c : p.Class) (n : p.Normalizer) (f : (T.ind c).Sec)
    (g : (B.group x).X) :
    (T.act c n f).1.1 g = J.extension c n (J.raw c n f g) := by
  obtain ⟨z, rfl⟩ := p.word_surjective n
  rw [← T.agree c z]
  let ρ := (T.ind c).levi.representation
  let e : (T.ind c).P := J.shift (p.word z).1.toAdd
  let v := (R.normalized p z.toWeyl c f).1.1 g
  let F := (R.extension p z.toWeyl (p.word z).1.toAdd c).toLinearEquiv
  change F v = F (ρ e (ρ e⁻¹ v))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

private theorem equivariant_of_words {G V H Z : Type*} [Group G] [Group H] [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} (op : Z → ρ.IntertwiningMap ρ)
    {q : Z → H} (hq : Function.Surjective q) (a : H →* Module.End ℂ V)
    (ha : ∀ z, (op z).toLinearMap = a (q z)) (n : H) (g : G) (f : V) :
    a n (ρ g f) = ρ g (a n f) := by
  obtain ⟨z, rfl⟩ := hq n
  rw [← ha]
  exact DFunLike.congr_fun ((op z).isIntertwining' g) f

/-- Compatibility of the catalog and the concrete conjugation with a Levi inclusion. -/
structure BlockData (A : PacketCoordinates B) (p : B.Presentation x) : Prop where
  parity : ∀ b, B.C.goodType (B.P p.residual).group b ↔ B.C.goodType (B.P x).group b
  selfDual : ∀ j, IsConjugateSelfDual ((A.conj.prodTrivial SL₂).prodTrivial SL₂)
    (A.blocks.rep (p.gl j)).val

set_option maxHeartbeats 2500000 in
/-- The normalized induction on the finite support with the actual summands,
normalizer, component homomorphism and factored operator. -/
def LiftData.stage (H : BlockData A p) (S : R.Splitting p N) :
    Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L.level M.level p.t where
  same := by
    change B.C.kind (B.P p.residual).group = B.C.kind (B.P x).group
    rw [B.kind, B.kind, B.group_eq, B.group_eq]
    have h := p.same
    generalize x.G = G at h ⊢
    generalize p.residual.G = G' at h ⊢
    cases G <;> cases G' <;> simp_all [Index.SameFamily, Index.kind]
  parity := H.parity
  block := p.gl
  co j := M.co _ (by
    rw [p.blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)))))
  dual := p.selfDual
  selfDual := H.selfDual
  blocks := by
    change (B.P x).blocks = _ + (B.P p.residual).blocks + _
    rw [p.blocks, add_comm (B.P p.residual).blocks]
    rfl
  retain := p.keep
  retains := p.keeps
  inc := p.blockInclusion
  data := counts p N L M
  ind := T.ind
  emb c := (S c).inc
  injective c b := Function.LeftInverse.injective (show Function.LeftInverse
      ((S c).proj b) ((S c).inc b) from (S c).retract b)
  decomposition d := uniqueSum (S ((B.packet p.residual).toSupport d))
  N := p.Normalizer
  s n := (p.componentHom n).toAdd
  s_one := congrArg Multiplicative.toAdd (map_one p.componentHom)
  s_mul a b := congrArg Multiplicative.toAdd (map_mul p.componentHom a b)
  res b := p.residualGen (Multiplicative.ofAdd b)
  perm σ := p.permGen ⟨σ.val, σ.property⟩
  refl := p.reflGen
  s_res b := congrArg Multiplicative.toAdd (p.componentHom_residual (Multiplicative.ofAdd b))
  s_perm σ := congrArg Multiplicative.toAdd (p.componentHom_perm ⟨σ.val, σ.property⟩)
  s_good j h := ⟨_, p.inserts ⟨j,h⟩ false,
    congrArg Multiplicative.toAdd (p.componentHom_refl_good j h)⟩
  s_bad j h := congrArg Multiplicative.toAdd (p.componentHom_refl_bad j h)
  extension := J.extension
  raw := J.raw
  op := T.act
  apply_op := J.eval
  equivariant c := equivariant_of_words (ρ := R.ind p c) (fun z => R.selfMap p z c)
    p.word_surjective (T.act c) (T.agree c)

/-- Normalization and multiplicativity hypotheses for all classes in support. -/
def Normalized (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ c : p.Class, R.NormalizedUnit p c ∧ (∃ U : R.Translates p c, U.Natural ∧ U.Composes) ∧
    R.ExtensionMultiplicative p c

/-- The twisted endoscopic extension formula at the identity Weyl element,
before changing the representative. -/
def ResidualScalars (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ (d : (B.packet p.residual).Occ) b v,
    (R.extension p 1 b ((B.packet p.residual).toSupport d)).toLinearEquiv v =
      (B.packet p.residual).pairing d b • v

end PacketCoordinates

open PacketCoordinates

set_option maxHeartbeats 1500000 in
/-- Realize the individual stages on the original packet support. The sign
change of the unique block is the word used in the reflection test. -/
def PacketStageStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x),
    Normalized R p → Nonempty (Action R p) ∧
    ∀ (A : PacketCoordinates B) (L : A.Row p.residual) (M : A.Row x)
      (T : Action R p) (J : LiftData L M T) (H : BlockData A p)
      (N : p.Counts) (S : R.Splitting p N),
      let P := J.stage N H S
      P.Generated ∧ (ResidualScalars R p → Nonempty P.Residual) ∧
      (p.t ≤ 1 → ∀ σ, P.perm σ = 1) ∧
      ∃ C : TowerModel R p N S P, C.word = p.word ∧
        (p.t = 1 → ∀ j, C.word p.flipAll = P.refl j)

end Langlands.Endoscopy.CoTempered
