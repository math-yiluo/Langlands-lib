import Langlands.Endoscopy.CoTempered.OrdinaryInduction

/-! # Opposite induction on the two component supports -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
universe g r h

namespace OrderedParts
variable {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {R : σ.IntertwiningMap σ}

/-- Splitting by support before applying the Aubert functor. -/
structure Split (M : AubertModel.{g,r,h} ρ A σ R) where
  X : Bool → M.Q.FullSubcategory
  inc : ∀ b, X b ⟶ M.tempered
  proj : ∀ b, M.tempered ⟶ X b
  retract : ∀ b, inc b ≫ proj b = 𝟙 _
  total : proj false ≫ inc false + proj true ≫ inc true = 𝟙 _

variable {M : AubertModel.{g,r,h} ρ A σ R} (S : Split M)

namespace Split

def source (b : Bool) := S.proj b ≫ S.inc b
def into (b : Bool) := M.D.map (S.inc b) ≫ M.ι.hom
def out (b : Bool) := M.ι.inv ≫ M.D.map (S.proj b)
def target (b : Bool) := S.out b ≫ S.into b
def act (b : Bool) (x : V) : V := SmoothRep.hom (S.target b).hom x

/-- Block entries in the source and its transported image. -/
def first (b c : Bool) := S.inc b ≫ M.temperedOperator ≫ S.proj c
def second (b c : Bool) := S.into b ≫ M.operator ≫ S.out c

/-- Compare the block maps after removing their Levi extensions. -/
def Regular (b c : Bool) : Prop :=
  ∃ P : OrdinaryInduction.Coefficients M.D M.I (S.X c),
    Nonempty (Deformation
      (dualMap M.D (Iso.refl _) P.middle (S.first b c ≫ P.extension.inv)).hom
      (S.second b c ≫ (P.target (Iso.refl _)).hom ≫ M.I.map P.f'.inv).hom)

end Split
end OrderedParts

/-- A single projection equation on each induction determines the support
permutation on both components. Test nonvanishing only on the full operator. -/
def OrderedPartsStatement : Prop :=
  ∀ {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {R : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ R) (S : OrderedParts.Split M)
    (ε : G) (p : Equiv.Perm Bool), A ≠ 0 →
    (∀ x, ρ ε (S.act false x) = S.act true (ρ ε x)) →
    S.source false ≫ M.temperedOperator = M.temperedOperator ≫ S.source (p false) →
    S.target false ≫ M.operator = M.operator ≫ S.target (p false) →
    (∀ b, S.Regular b (p b)) → Nonempty M.Componentwise

end Langlands.Endoscopy.CoTempered
