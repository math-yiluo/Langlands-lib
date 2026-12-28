import Langlands.Endoscopy.Classification.LateSupplement
import Langlands.Endoscopy.Classification.LateArthurShift

/-! # Removing the stable Levi defect with a supplementary block -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open GlobalPacket Parameter.GlobalGL

universe u v w i g r o e a b d l m n p q

namespace Late.Supplement

/-- Compatible families and the local expansion at an exceptional place.
The two sets of spectral labels may incorporate outer orbits. -/
structure System where
  Test : Type a
  Away : Type b
  away : Test → Away
  Rep : Type d
  Space : Rep → Type a
  test : ∀ π, Test → Space π
  trace : ∀ π, Space π → ℂ
  Local : Type l
  character : Local → Test → ℂ
  forbidden : Set Local
  HeckeType : Type m
  hecke : Test → HeckeType

namespace System
variable (Y : System.{a,b,d,l,m})

/-- The nonnegative spectral side agrees on compatible tests with the local
side, supported on allowed labels with a bound for each Hecke type. -/
structure Relation (c : Y.Rep → ℝ) (δ : Y.Local → Y.Away → ℂ) : Prop where
  positive : ∀ π, 0 ≤ c π
  vanish : ∀ τ ∈ Y.forbidden, ∀ z, δ τ z = 0
  support : ∃ bound : Y.HeckeType → Finset Y.Local, ∀ f τ, τ ∉ bound (Y.hecke f) →
    δ τ (Y.away f) * Y.character τ f = 0
  comparison : ∀ f, HasSum (fun π => (c π : ℂ) * Y.trace π (Y.test π f))
    (∑' τ, δ τ (Y.away f) * Y.character τ f)

/-- The coefficient separation needed from Arthur, Corollary 3.5.3. -/
def Separates : Prop := ∀ c δ, Y.Relation c δ → ∀ π, c π = 0

/-- Spectral data for the comparison with a fixed composite datum.
`tensor` supplies tests realizing the pure tensors on the two factors. -/
structure Expansion (U : Type n) (M : Type p) where
  c : Y.Rep → ℝ
  δ : Y.Local → Y.Away → ℂ
  b : ℂ
  composite : Set Y.Rep
  tensor : ∀ π : composite, U → M → Y.Space π.val

/-- The composite datum contributes the indicated product on pure tensors
with a nonzero prefactor. The coefficients are those of the comparison. -/
def Expansion.Contains {Y : System.{a,b,d,l,m}} {U : Type n} {M : Type p}
    (D : Y.Expansion U M) (first : U → ℂ) (Λ : M → ℂ) : Prop :=
  D.b ≠ 0 ∧ ∀ u z, HasSum (fun π : D.composite =>
    (D.c π.val : ℂ) * Y.trace π.val (D.tensor π u z)) (D.b * first u * Λ z)

end System

end Late.Supplement

open Late.Supplement

/-- Conditional exceptional case of the principal stable formula. The two
nonvanishing arguments use smaller degree and the single-block condition
at the same auxiliary places, respectively. -/
def LatePrincipalStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places},
    PacketTable.SimpleLifts.Assembly T → ∀ i : D.blocks.Index,
    PacketTable.SimpleLifts.Supplementary T i →
  ∀ (R : PairFactors D.blocks) (h : R.Signs)
    {U : Type n} {M : Type p} [AddCommGroup M] [Module ℂ M] {F : Type q}
    (stable standard : F → ℂ) (restrict : F → M) (Λ : M →ₗ[ℂ] ℂ) (scale : ℂ)
    (first : U → ℂ) (Y : T.V → System.{a,b,d,l,m})
    (expansion : ∀ v, (Y v).Expansion U M),
    (∀ f, stable f = Late.Slice.scalar (s := D.blocks) (k := x.G.kind) *
      (h.epsilon (Late.arthur D.blocks x.G.kind).val * standard f) - scale * Λ (restrict f)) →
    (∀ v, Detects i (T.aux v).localization →
      (Y v).Separates ∧ (Y v).Relation (expansion v).c (expansion v).δ ∧
      (expansion v).Contains first Λ) →
    (i.val.degree < x.G.degree → ∃ u, first u ≠ 0) →
    (Subsingleton D.blocks.Index →
      (∀ v a b, (T.aux v).localization.family.iso.r a b → a = b) →
      (∃ pull : F → U, ∀ f, standard f = first (pull f) + Λ (restrict f)) ∧
      (∀ μ : M →ₗ[ℂ] ℂ, ∃ f, standard f ≠ μ (restrict f))) →
    Λ = 0 ∧ ∀ f, stable f = Late.Slice.scalar (s := D.blocks) (k := x.G.kind) *
      (h.epsilon (Late.arthur D.blocks x.G.kind).val * standard f)

end Langlands.Endoscopy.Classification
