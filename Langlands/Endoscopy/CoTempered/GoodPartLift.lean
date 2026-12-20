import Langlands.Endoscopy.CoTempered.GoodPartSource
import Langlands.Endoscopy.CoTempered.GoodPartStandard
import Langlands.Endoscopy.CoTempered.GoodPartHNT

/-! # Lifting highly non-tempered packet occurrences through irreducible induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet StandardModules
open scoped Classical

universe u v w i g r o a l t e

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {b₀ : ℕ} {d : HalfMultisegment Λ} {K₀ K₁ : LocalGroup.{g}} {z z' : Key K}

/-- The same discarded GL class induces vertically on the two sides of the
one-block induction. Exchange is an equality of classes for every input,
before choosing any highly non-tempered summand. -/
structure BadInductions (N : p.Counts) (M : q.Counts)
    (F : InfinitesimalData.{u,v,w,e} B.C) (J : B.Duality) (D : S.GLModel b₀ d)
    (γ : (S.linear b₀).Irr.{g,r}) (K₀ K₁ : LocalGroup.{g}) (z z' : Key K) where
  head : D.Head γ
  left : VerticalInduction D (B.group p.residual) (B.group q.residual) K₀ K₁
  right : VerticalInduction D (B.group x) (B.group y) (B.group z) (B.group z')
  inducing : AubertInduction B F J p.residual q.residual left.full γ
  ambient : AubertInduction B F J x y right.full γ
  exchange : ∀ (k : (B.packet q.residual).Occ) (j : (B.packet p.residual).Occ),
    InducesClass B p.residual q.residual left.full γ k ((B.packet p.residual).label j) →
    ∀ A : M.Summand ((B.packet q.residual).label k) → (B.group x).Irr.{g,r},
      (∀ s, InducesClass B x y right.full γ (M.matchOcc ⟨k,s⟩) (A s)) →
        (∑ s, Finsupp.single (A s) (1 : ℂ)) =
        (∑ r, Finsupp.single (N.label ((B.packet p.residual).label j) r) 1)

variable {N : p.Counts} {M : q.Counts} {F : InfinitesimalData.{u,v,w,e} B.C}
    {J : B.Duality} {D : S.GLModel b₀ d} {γ : (S.linear b₀).Irr.{g,r}}

/-- The corresponding exchange on tempered parts. The two vertical classes
come from actual splittings. The lower horizontal edge enumerates the
constituents by occurrences of a single tempered packet. -/
structure CentralInductions (P : BadInductions N M F J D γ K₀ K₁ z z')
    (ρ : Λ) (a b : ℕ+) (τ₁ : K₁.Irr.{g,r}) where
  T : K₀.Irr.{g,r} →₀ ℂ
  V : (B.group z').Irr.{g,r} → (B.group z).Irr.{g,r} →₀ ℂ
  split : SplitClass.{g,r,_,o} K₀ (P.left.central.ind τ₁) T
  splits : ∀ c, SplitClass.{g,r,_,o} (B.group z)
    (P.right.central.ind ((B.packet z').label c)) (V ((B.packet z').label c))
  temp : B.TemperedSubset z
  f : (B.P z').family.Full →+ (B.P z).family.Full
  gen : ∀ l r, (B.P z).block l = (B.P z').block r →
    f ((B.P z').family.gen r) = (B.P z).family.gen l
  branch : (B.packet z').Branching (B.packet z) f V
  H : K₀.Irr.{g,r} → (B.group z).Irr.{g,r} →₀ ℂ
  natural : ∀ τ σ, ∃ n : ℕ, H τ σ = n
  support : ∀ τ σ, S.HNTTempered ρ a b τ σ → H τ σ ≠ 0
  ι : Type t
  [finite : Fintype ι]
  L : ι → (B.packet z').Occ
  lower : ∀ i, S.HNTTempered ρ a b τ₁ ((B.packet z').label (L i))
  exchange : ∑ τ ∈ T.support, T τ • H τ = ∑ i, V ((B.packet z').label (L i))

attribute [instance] CentralInductions.finite

/-- Uniqueness for actual standard modules, with the ambient and residual
classical groups fixed. -/
def StandardUnique (S : StandardModules.{g,r,l} Λ) (H K₀ : LocalGroup.{g}) : Prop :=
  ∀ (π : H.Irr.{g,r}) (m n : HalfMultisegment Λ) (τ σ : K₀.Irr.{g,r}),
    S.IsStandardModule π m τ → S.IsStandardModule π n σ → m = n ∧ τ = σ

/-- Select the inducing occurrence. For its standard data, find a highly
non-tempered summand inducing the specified larger mark, with the correct
standard data and all three character comparisons. -/
def GoodPartLiftStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {U : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : U.Operators) {x y : Key K} {p : B.Presentation x} {q : B.Presentation y}
    {N : p.Counts} {M : q.Counts}, R.Realizes p N → R.Realizes q M → GoodPart p q →
    ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} (ρ : Λ) (a b : ℕ+),
    ExistenceInputs N S ρ a b → ExistenceInputs M S ρ a b →
    ∀ {F : InfinitesimalData.{u,v,w,e} B.C} {J : B.Duality} {b₀ : ℕ} {d : HalfMultisegment Λ}
      {D : S.GLModel b₀ d} {γ : (S.linear b₀).Irr.{g,r}} {K₀ K₁ : LocalGroup.{g}}
      {z z' : Key K} (P : BadInductions N M F J D γ K₀ K₁ z z'),
    StandardUnique S (B.group p.residual) K₀ →
    ∀ (j : N.Occ) (m₀ : HalfMultisegment Λ) (τ₀ : K₀.Irr.{g,r}) (c₀ : (B.packet z).Occ),
    S.IsStandardModule ((B.packet p.residual).label j.1) m₀ τ₀ →
    S.HNTTempered ρ a b τ₀ ((B.packet z).label c₀) →
    S.IsStandardModule (N.label _ j.2) (m₀.hnt ρ a b) ((B.packet z).label c₀) →
    ∃ k : (B.packet q.residual).Occ,
      InducesClass B p.residual q.residual P.left.full γ k ((B.packet p.residual).label j.1) ∧
      SamePairing B p.residual q.residual j.1 k ∧
      ∀ (m : HalfMultisegment Λ) (τ₁ : K₁.Irr.{g,r}),
      S.IsStandardModule ((B.packet q.residual).label k) m τ₁ →
      ∀ C : CentralInductions.{u,v,w,i,g,r,o,l,t,e} P ρ a b τ₁,
      m₀ = m + S.positive d ∧ C.T τ₀ ≠ 0 ∧
      ∃ (s : M.Summand ((B.packet q.residual).label k)) (c : (B.packet z').Occ),
        InducesClass B x y P.right.full γ (M.matchOcc ⟨k,s⟩) (N.label _ j.2) ∧
        C.V ((B.packet z').label c) ((B.packet z).label c₀) = 1 ∧
        S.HNTTempered ρ a b τ₁ ((B.packet z').label c) ∧
        S.IsStandardModule (M.label _ s) (m.hnt ρ a b) ((B.packet z').label c) ∧
        SamePairing B x y (N.matchOcc j) (M.matchOcc ⟨k,s⟩) ∧ SamePairing B z z' c₀ c

end Langlands.Endoscopy.CoTempered
