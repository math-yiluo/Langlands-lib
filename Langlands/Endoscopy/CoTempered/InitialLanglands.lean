import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.GoodPartLift

/-! # Opposite standard modules on the initial Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Finsupp
open scoped Classical

universe g r i o w t v k l
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
  {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (f : Λ → W)

namespace InitialLanglands

/-- Record the positive segment from the factor used in the opposite induction. -/
def reflect (s : HalfSegment Λ) : W × ℤ × ℕ := (f (S.dual s.ρ),-s.mid,s.len)

/-- An actual embedding with the factors listed in induction order. -/
def Listed (q : TableIrr B) (xs : List (W × ℤ × ℕ)) {H : LocalGroup.{g}}
    (τ : H.Irr.{g,r}) : Prop :=
  ∃ (m : HalfMultisegment Λ) (L : S.Induced (B.Y.group q.1) H (S.opposite m)),
    List.ofFn (reflect S f ∘ L.seg) = xs ∧
    ∃ ι : ((B.Y.group q.1).model q.2).representation.IntertwiningMap (L.ind τ), Function.Injective ι

/-- Standard modules with the two irreducible classes indexed on the same table. -/
def Standard (q : TableIrr B) (m : HalfMultisegment Λ) (x : TableIrr B) : Prop :=
  S.IsStandardModule (H := B.Y.group q.1) (K := B.Y.group x.1) q.2 m x.2

/-- The standard module has a residual occurrence at a good tempered key. -/
def Supported (q : TableIrr B) : Prop :=
  ∃ (m : HalfMultisegment Λ) (x : TableOcc B), Standard S q m x.code

/-- Ordered opposite embeddings and uniqueness of Langlands data. -/
structure Comparison (B : PacketTable.{t,v,k,i,g,r,o} K) : Prop where
  twice : ∀ ρ, f (S.dual (S.dual ρ)) = f ρ
  trivial : ∀ t : TableOcc B, Standard S t.code 0 t.code
  index : ∀ (q x y : TableIrr B) m n, Standard S q m x → Standard S q n y → x.1 = y.1
  unique : ∀ G H, StandardUnique S (B.Y.group G) (B.Y.group H)
  sub : ∀ (q : TableIrr B) m (x : TableOcc B), Standard S q m x.code →
    S.Embeds (H := B.Y.group q.1) (K := B.Y.group x.code.1) q.2 m x.code.2
  ag : ∀ (q : TableIrr B) m (x : TableOcc B), HalfMultisegment.Positive m →
    S.Embeds (H := B.Y.group q.1) (K := B.Y.group x.code.1) q.2 m x.code.2 → Standard S q m x.code

/-- Interchange of unlinked factors and removal of one leading negative singleton. -/
structure Moves (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) : Prop where
  swap : ∀ (q : TableIrr B) (H : LocalGroup.{g}) (τ : H.Irr.{g,r}) l r b c (y d : ℕ),
    2 ≤ d → d-1 ≤ y → Listed S f q (l ++ (c,(y : ℤ),y+1) :: halfPoint b d :: r) τ →
    Listed S f q (l ++ halfPoint b d :: (c,(y : ℤ),y+1) :: r) τ
  remove : ∀ (q : TableIrr B) (H : LocalGroup.{g}) (τ : H.Irr.{g,r}) l b d, 2 ≤ d →
    Listed S f q (halfPoint b d :: l) τ →
    ∃ p, single p 1 ≤ N b d (single q 1) ∧ Listed S f p l τ

/-- The head embeds with this specific ordering of the opposite factors. -/
def HeadAt (q : TableIrr B) : Prop :=
  ∀ (m : HalfMultisegment Λ) (H : LocalGroup.{g}) (τ : H.Irr.{g,r})
    (L : S.Induced (B.Y.group q.1) H m), Antitone (fun i => (L.seg i).mid) →
    HasHead (L.ind τ) q.2 → Listed S f q (List.ofFn (recordSegment f ∘ L.seg)) τ

/-- Insertion of a single interval with one endpoint zero. -/
def Insert (b : W) (y : ℕ) (m n : HalfMultisegment Λ) : Prop :=
  if 0 < y then ∃ ρ, f ρ = b ∧ n = ⟨ρ,(y : ℤ),⟨y+1,by omega⟩⟩ ::ₘ m else n = m

end InitialLanglands

open InitialLanglands
variable [DecidableEq W] (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))
  (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ))

/-- The duality and the one-line embedding calculation on reduced tempered members. -/
structure InitialDualModels : Prop where
  supported : ∀ x : TableOcc B, Supported S (A x.code)
  fixed : ∀ x : TableOcc B, InitialDiscrete T.system x → A x.code = x.code
  multiplicity : ∀ b d, 2 ≤ d → ∀ p q, T.jac b d (single p 1) q = N b d (single (A p) 1) (A q)
  rebuild : ∀ (σ τ : TableOcc B) b k y n m, InitialReduced T.system σ → InitialReduced T.system τ →
    (b,1) ∈ T.system.param σ → (∀ d, (b,d) ∈ T.system.param σ → Odd d) →
    (T.system.param τ).count (b,1) ≤ 1 → 0 < n → 0 < m →
    (N b 1 ^ (k+1)) (single (A σ.code) 1) = 0 →
    ascentJacquet N b k y (single (A σ.code) n) = single (A τ.code) m →
    ∀ M (t : TableOcc B), Standard S (A τ.code) M t.code →
    ∃ (M' : HalfMultisegment Λ) (t' : TableOcc B), Insert f b y M M' ∧
      S.Embeds (H := B.Y.group (A σ.code).1) (K := B.Y.group t'.code.1) (A σ.code).2 M' t'.code.2 ∧
      ((I b ^ (k - if 0 < y then 1 else 0)) (single t.code 1)) t'.code ≠ 0

/-- Construct the recorded data of the initial operators from actual standard modules. -/
def InitialLanglandsStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (f : Λ → W)
    (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ)),
    Nonempty (TableOcc B) → Comparison S f B → InitialDualModels S f T A N I →
    ∃ O : InitialOperators T, O.A = A ∧ O.neg = N ∧ O.ind = I ∧
      (∀ x : TableOcc B, O.ReadsAt S f (A x.code)) ∧
      (Moves S f N → (∃ emb, InitialOpposite O.neg O.res O.seg emb) ∧
        ∀ q, HeadAt S f q → O.PullAt S f q)

end Langlands.Endoscopy.CoTempered
end
