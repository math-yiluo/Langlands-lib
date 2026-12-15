import Langlands.Endoscopy.Parameter.GlobalGL

/-! # Localization of formal sums and comparison on a single block -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.GlobalGL

universe u v

/-- Degree, multiplicities and duality, with one local component or an ordered split pair. -/
def LocalizationStatement : Prop :=
  ∀ (A : CuspidalData.{u}) (s : FormalSum A.Class),
    dual A (dual A s) = s ∧ degree (dual A s) = degree s ∧
    (SelfDual A s ↔ ∀ b, multiplicity s (dualBlock A b) = multiplicity s b) ∧
    ∀ (k : LocalKind) (W : Type v) [Group W] [TopologicalSpace W] (f : Components A k W),
      degree (localize f s) = degree s ∧
      (∀ D : ConjugationData W, Compatible D f f →
        DualSums D (localize f s) (localize f (dual A s))) ∧
      ∀ g : Components A k W,
        let p := localizeSplit f g s
        let q := localizeSplit f g (dual A s)
        let D := ConjugationData.untwisted W
        degree p.1 = degree s ∧ degree p.2 = degree s ∧
        (Compatible D f g → Compatible D g f →
          DualSums D p.2 q.1 ∧ DualSums D p.1 q.2)

/-- Comparison with the enlarged local parameter space of `LocalGL` on each block. -/
def BlockRealizationStatement : Prop :=
  ∀ (k : LocalKind) (W : Type v) [Group W] [TopologicalSpace W]
    (b : Block (LocalLabel k W)), ∃! c : PlusClass k W b.degree, RealizesBlock b c

namespace Examples

/-- Three formal labels in each rank, one fixed and two exchanged. -/
def labels : CuspidalData where
  Class _ := Option Bool
  dual _ := Option.map Bool.not
  involutive _ := by
    rintro (_ | (_ | _)) <;> rfl

def fixed : Block labels.Class := ⟨2, none, 2⟩
def moving (i : Bool) : Block labels.Class := ⟨1, some i, 1⟩

def repeated : FormalSum labels.Class := fixed ::ₘ fixed ::ₘ 0
def pair : FormalSum labels.Class := moving false ::ₘ moving true ::ₘ 0

example : multiplicity repeated fixed = 2 := by simp [multiplicity, repeated]
example : degree repeated = 8 := rfl
example : SelfDual labels repeated := rfl
example : exponents fixed.n = [1/2, -1/2] := by decide +kernel
example : dualBlock labels (moving false) = moving true := rfl
example : dualBlock labels (moving false) ≠ moving false := by
  change moving true ≠ moving false
  simp [moving, labels]
example : SelfDual labels pair := by
  change moving true ::ₘ moving false ::ₘ 0 = moving false ::ₘ moving true ::ₘ 0
  exact Multiset.cons_swap _ _ _
example : Generic pair := by simp [Generic, pair, moving]
example : degree pair = 2 := rfl

variable {W : Type v} [Group W] [TopologicalSpace W]

/-- The same rank-two L-class occurs twice, each time with the standard Arthur factor. -/
example (f : Components labels .nonarchimedean W) :
    localize f repeated = ⟨2, f 2 none, 2⟩ ::ₘ ⟨2, f 2 none, 2⟩ ::ₘ 0 := rfl

/-- Over a split place use the value on the opposite global label in each component
when localizing the dual. -/
example (f g : Components labels .archimedean W) :
    localizeSplit f g (dual labels pair) =
      (⟨1, f 1 (some true), 1⟩ ::ₘ ⟨1, f 1 (some false), 1⟩ ::ₘ 0,
       ⟨1, g 1 (some true), 1⟩ ::ₘ ⟨1, g 1 (some false), 1⟩ ::ₘ 0) := rfl

/-- Specialize the split conclusion to the two-element orbit. -/
example (h : LocalizationStatement.{0,v}) (f g : Components labels .archimedean W)
    (hfg : Compatible (.untwisted W) f g) (hgf : Compatible (.untwisted W) g f) :
    DualSums (.untwisted W) (localize g pair) (localize f pair) := by
  have hs : SelfDual labels pair := Multiset.cons_swap (moving true) (moving false) 0
  have hx := (((h labels pair).2.2.2 .archimedean W f).2.2 g).2.2 hfg hgf
  change dual labels pair = pair at hs
  rw [hs] at hx
  exact hx.1

/-- Specialize the comparison to one copy of the repeated block at a finite place. -/
example (h : BlockRealizationStatement.{v}) (φ : LRep .nonarchimedean W 2) :
    ∃ ψ : PlusRep .nonarchimedean W 4,
      ∀ (w : W) (d a : SL₂) (i j r s : Fin 2),
        (ψ.val ((w, d), a)).val (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) =
          (φ.val (w, d)).val i j * arthurEntry 2 a r s := by
  obtain ⟨_, hc, _⟩ := h .nonarchimedean W ⟨2, lClassOf φ, 2⟩
  obtain ⟨ψ, _, hψ⟩ := hc φ rfl
  exact ⟨ψ, fun w d => hψ (w, d)⟩

end Examples
end Langlands.Endoscopy.Parameter.GlobalGL
