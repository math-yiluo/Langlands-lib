import Langlands.Endoscopy.CoTempered.JacquetExpansion
import Langlands.Endoscopy.Parameter.BlockSum

/-! # Block sums and the ordinary parameter in case (a) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u w g r i o

/-- Combining two presentations of twisted Deligne blocks and the empty
presentation at degree zero. The block bases are fixed throughout. -/
def InitialFamilySumStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {W : Type w} {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)),
    (∀ {N n k : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) N}
      {φ' : LRep nonarchimedean (weilSubgroup F E) n} {Q : LRep nonarchimedean (weilSubgroup F E) k}
      {Δ Γ : Multiset (W × ℤ × ℕ)}, IsBlockSum φ φ' Q →
      InitialFamilyShape F E φ' ρ Δ → InitialFamilyShape F E Q ρ Γ →
      InitialFamilyShape F E φ ρ (Δ + Γ)) ∧
    ∀ φ : LRep nonarchimedean (weilSubgroup F E) 0, InitialFamilyShape F E φ ρ 0

namespace JacquetGamma
variable {W : Type w} [DecidableEq W]
    {X Y : StarCaseData.{u,g,r,i,o,w} W} {C : StarChain X.φ₀ X.p₀}

/-- Both ranks in the same field coordinates. The two Arthur parameters are
presented separately. For the ordinary parameters the inputs are the smaller
presentation, a block sum, and the shape of its added term. -/
structure SplitA (X Y : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) where
  n' : ℕ
  ψ' : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  φ' : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  factors : Y.D.factors = { X.D.factors with n := n', ψ₀ := ψ', φπ₀ := φ' }
  kQ : ℕ
  Q : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) kQ
  splitL : IsBlockSum X.D.factors.φπ₀ φ' Q
  Δ : Multiset (W × ℤ × ℕ)
  τ : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) X.D.factors.h
  m : W → ℕ
  ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) (m b)
  first : ∀ x : SL₂, τ.val (1,x) = 1
  second : ∀ b (x : SL₂), (ρ b).val (1,x) = 1
  gl : InitialGLShape X.D.factors.F X.D.factors.E (associatedArtinRep X.D.factors.conjugateGL) τ X.D.b
  arthur : InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep X.D.factors.ψ₀) ρ
    (initialStrings X.φ₀)
  arthur' : InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep ψ') ρ
    (initialStrings Y.φ₀)
  standard' : InitialFamilyShape X.D.factors.F X.D.factors.E φ' ρ Δ
  added : InitialFamilyShape X.D.factors.F X.D.factors.E Q ρ (extendA C 0)
  infinitesimal : Infinitesimal X.D.factors
  infinitesimal' : Infinitesimal Y.D.factors

namespace SplitA
variable (S : SplitA X Y C) (sum : InitialFamilySumStatement.{u,w})

/-- Present the larger ordinary parameter including the final segment pair. -/
def source (S : SplitA X Y C) (sum : InitialFamilySumStatement.{u,w}) :
    Family X.D.factors X.φ₀ (extendA C S.Δ) where
  τ := S.τ
  m := S.m
  ρ := S.ρ
  first := S.first
  second := S.second
  gl := S.gl
  arthur := S.arthur
  standard := by
    have h := (sum _ _ S.ρ).1 S.splitL S.standard' S.added
    simpa only [extendA, zero_add, add_assoc] using h
  infinitesimal := S.infinitesimal

private theorem conjugateGL_with (Z : StarFactors.{u}) {n : ℕ}
    (ψ : ARep nonarchimedean (weilSubgroup Z.F Z.E) n)
    (φ : LRep nonarchimedean (weilSubgroup Z.F Z.E) n) :
    ({ Z with n := n, ψ₀ := ψ, φπ₀ := φ } : StarFactors.{u}).conjugateGL = Z.conjugateGL := by
  rcases Z with ⟨p,F,E,_ | s⟩ <;> rfl

/-- Use the same GL factor and the same Weil bases on both sides, so the
comparison of residue cardinalities and spectra follows from the coordinates. -/
def models (line : Line (S.source sum) X.block C.ρ) : ModelsA X Y C := by
  have h : ∃ H : Family Y.D.factors Y.φ₀ S.Δ, H.spectrum = (S.source sum).spectrum := by
    have hi := S.infinitesimal'
    rw [S.factors] at hi ⊢
    refine ⟨⟨S.τ,S.m,S.ρ,S.first,S.second,?_,S.arthur',S.standard',hi⟩,rfl⟩
    rw [conjugateGL_with]
    exact S.gl
  exact ⟨S.Δ,S.source sum,h.choose,by rw [S.factors],h.choose_spec,line⟩

end SplitA
end JacquetGamma
end Langlands.Endoscopy.CoTempered
