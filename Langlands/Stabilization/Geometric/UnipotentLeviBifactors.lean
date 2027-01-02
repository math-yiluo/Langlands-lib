import Langlands.Stabilization.Geometric.UnipotentRowAdjustments
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof
import Langlands.Global.FiniteCompletionLocalField

/-! # Relative factors at a finite Levi inclusion -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open TransferRow
variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S S' : Setting F} {d : S.Datum} {d' : S'.Datum}
    {Z : GlobalCentralTorus S.G} {Z' : GlobalCentralTorus S'.G}
    {R : Realization d} {R' : Realization d'} {ξ : Z.Character} {ξ' : Z'.Character}
    {T : TransferSetup R ξ} {U : TransferSetup R' ξ'}
    {P : T.ProductFormula} {Q : U.ProductFormula} {w : FinitePlace F}

private local instance valuation (w : FinitePlace F) : ValuativeRel (AtPlace F (.inr w)) :=
  FiniteCompletion.valuativeRel w
private local instance nonarch (w : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr w)) :=
  FiniteCompletion.isNonarchimedeanLocalField w

/-- Comparison on a relation between actual local matching pairs.
Only the relative factors on the common locus need presentations. -/
structure LeviBifactors (P : T.ProductFormula) (Q : U.ProductFormula) (w : FinitePlace F) where
  rel : T.Pair (.inr w) → U.Pair (.inr w) → Prop
  small : Bifactor (AtPlace F (.inr w)) (T.Pair (.inr w))
  large : Bifactor (AtPlace F (.inr w)) (U.Pair (.inr w))
  roots : ∀ x y, rel x y → Bifactor.RootRestriction (small.roots x) (large.roots y)
  cycles : ∀ x y, rel x y → ∀ a b, rel a b →
    Bifactor.PairingRestriction (small.cycles x a) (large.cycles y b)
  left : ∀ x y, rel x y → ∀ a b, rel a b → P.relative (.inr w) x a = small.relative x a
  right : ∀ x y, rel x y → ∀ a b, rel a b → Q.relative (.inr w) y b = large.relative y b

namespace LeviBifactors

variable (B : LeviBifactors P Q w)
    {x a : T.Pair (.inr w)} {y b : U.Pair (.inr w)}

theorem relative (h : B.rel x y) (h₀ : B.rel a b) :
    P.relative (.inr w) x a = Q.relative (.inr w) y b := by
  rw [B.left _ _ h _ _ h₀,B.right _ _ h _ _ h₀]
  exact (Bifactor.leviBifactor B.small B.large B.rel B.roots B.cycles).1 _ _ h _ _ h₀

variable {Y : TransferData T} {Y' : TransferData U} {c : T.BasePoint} {c' : U.BasePoint}
    {hn : Y.Normalization P c} {hn' : Y'.Normalization Q c'}
    {hv : S.IsAdmissible V} {hv' : S'.IsAdmissible V}
    (u : (Reference.ofNormalization hn hv).Adjustment (Reference.ofNormalization hn' hv'))

/-- Compute the multiplier using one pair on the common locus, even
when the base points of the two global normalizations are unrelated. -/
def multiplier (a : T.Pair (.inr w)) (b : U.Pair (.inr w)) : ℂˣ :=
  u.χ (.inr w) * Q.relative (.inr w) b (c'.atPlace (.inr w)) /
    P.relative (.inr w) a (c.atPlace (.inr w))

theorem compare (h : B.rel x y) (h₀ : B.rel a b) :
    multiplier u a b * P.relative (.inr w) x (c.atPlace (.inr w)) =
    u.χ (.inr w) * Q.relative (.inr w) y (c'.atPlace (.inr w)) := by
  rw [P.cocycle _ x a,Q.cocycle _ y b,B.relative h h₀,multiplier]
  rw [← mul_assoc,mul_right_comm,div_mul_cancel,mul_assoc,mul_comm (Q.relative _ b _)]

theorem multiplier_eq (h : B.rel x y) (h₀ : B.rel a b) :
    multiplier u x y = multiplier u a b := by
  apply mul_right_cancel (b := P.relative (.inr w) x (c.atPlace (.inr w)))
  rw [B.compare u h h,B.compare u h h₀]

/-- With the ratio of base values as adjustment, the multiplier is
the ratio of the actual absolute factors at the chosen points. -/
theorem multiplier_ofBase (hn : Y.Normalization P c) (hn' : Y'.Normalization Q c')
    (hv : S.IsAdmissible V) (hv' : S'.IsAdmissible V)
    (a : T.Pair (.inr w)) (b : U.Pair (.inr w)) :
    multiplier (Reference.Adjustment.ofBase (Reference.ofNormalization hn hv)
      (Reference.ofNormalization hn' hv')) a b = Y'.value (.inr w) b / Y.value (.inr w) a := by
  rw [hn'.compare _ b,hn.compare _ a]
  simp only [multiplier,Reference.Adjustment.ofBase,Reference.ofNormalization,
    div_eq_mul_inv,mul_inv_rev]
  ac_rfl

variable {z : (Y.matrix.locus (.inr w)).regular} {q : (Y'.matrix.locus (.inr w)).regular}
    (I : OrbitMap Y.matrix Y'.matrix (.inr w) z q)

def Over : Prop :=
  ∀ p hp, B.rel ⟨z,p,hp⟩ ⟨q,I.lift p hp,I.image p hp⟩

theorem along (hi : B.Over I) (h₀ : B.rel a b) :
    u.Along I (multiplier u a b : ℂ) := by
  intro p hp
  exact congrArg Units.val (B.compare u (hi p hp) h₀)

/-- Agreement of absolute factors at one related pair suffices for
the whole row, with no test multiplier. -/
theorem along_one (hn : Y.Normalization P c) (hn' : Y'.Normalization Q c')
    (hv : S.IsAdmissible V) (hv' : S'.IsAdmissible V)
    (hi : B.Over I) (h₀ : B.rel a b) (he : Y'.value (.inr w) b = Y.value (.inr w) a) :
    (Reference.Adjustment.ofBase (Reference.ofNormalization hn hv)
      (Reference.ofNormalization hn' hv')).Along I 1 := by
  have ht := B.along (Reference.Adjustment.ofBase (Reference.ofNormalization hn hv)
    (Reference.ofNormalization hn' hv')) I hi h₀
  simpa [multiplier_ofBase,he] using ht

theorem along_base (hi : B.Over I) (h₀ : B.rel (c.atPlace (.inr w)) (c'.atPlace (.inr w))) :
    u.Along I (u.χ (.inr w) : ℂ) := by
  intro p hp
  have he := B.relative (hi p hp) h₀
  exact congrArg (fun t : ℂˣ => (u.χ (.inr w) : ℂ) * t.val) he

/-- An empty source matching set allows any multiplier. Otherwise use
one of its own points to determine the multiplier on the entire row. -/
theorem exists_along (hi : B.Over I) : ∃ t : ℂˣ, u.Along I (t : ℂ) := by
  by_cases h : ∃ p, (Y.matrix.locus (.inr w)).image z.val p
  · obtain ⟨p,hp⟩ := h
    exact ⟨_,B.along u I hi (hi p hp)⟩
  · exact ⟨1,fun p hp => (h ⟨p,hp⟩).elim⟩

end LeviBifactors
end Langlands.Stabilization.Geometric.RegularOrbit
