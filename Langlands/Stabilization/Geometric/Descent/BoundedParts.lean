import Langlands.Stabilization.Geometric.Descent.CentralOrigin
import Langlands.Stabilization.Geometric.EllipticRationality
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Bounded global parts of extended elliptic labels -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)}
    {ζ : Z.Character} {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- The bounded variant of `GlobalPart`, including the quasi-split alternative
for a class that need not lift rationally to the given inner form. -/
def BoundedGlobalPart (ζ : Z.Character) (S : Finset (Place F)) (p : ζ.Part S) : Prop :=
  (∃ (i : G.Index) (x : (G.component i).points), G.BoundedOutside S i x ∧
    (⟨G.indices S i, G.rationalAt S i x⟩ : G.Points S) ∈ ζ.locus S p) ∨
  ∃ (t : GlobalQuasiSplitTwist G) (x : t.star.points) (y : G.Points S),
    BoundedOutside S x ∧ y ∈ ζ.locus S p ∧ t.MatchesPoint x S y

theorem BoundedGlobalPart.globalPart {p : ζ.Part S} (h : BoundedGlobalPart ζ S p) :
    ζ.GlobalPart S p := by
  rcases h with ⟨i, x, _, hx⟩ | ⟨t, x, y, _, hy, hm⟩
  · exact Or.inl ⟨i, x, hx⟩
  · exact Or.inr ⟨t, x, y, hy, hm⟩

/-- Arithmetic compatibility of the image of stable labels with bounded
global classes, independently of admissibility and of all coefficients. -/
def PreservesBoundedParts (E : AuxiliaryTransfer D) : Prop :=
  ∀ (d : ↥E.basis.Δ) (δ : D.ΔE), E.image d = some δ →
    BoundedGlobalPart E.character S d.val.1 → BoundedGlobalPart ζ S δ.1

theorem boundedPart_ordinary {a : D.Γ} (h : a ∈ D.Γell) :
    BoundedGlobalPart ζ S a.1 := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨i, x, _, _, _, hx, hb⟩ := hc
  exact Or.inl ⟨i, x, hb, _, D.liesOver _, c.val, D.orbitalPart c, hx⟩

variable {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved)

/-- Lower stable indices and the two changes of basis propagate the
bounded global part property through the whole solution. -/
theorem boundedParts
    (htr : ∀ A ∈ W.cases, ∀ e, PreservesBoundedParts (A.C.proper.aux e)) :
    ∀ A ∈ W.cases, (∀ δ ∈ A.C.ΔEell, BoundedGlobalPart A.ζ A.V δ.1) ∧
      ∀ a ∈ A.C.ΓEell, BoundedGlobalPart A.ζ A.V a.1 := by
  intro A
  apply (measure fun B : CoefficientCase.{0,0,0,0} F => B.G.inductionRank).wf.induction A
  intro B ih hB
  have hall : ∀ δ ∈ B.C.ΔEell, BoundedGlobalPart B.ζ B.V δ.1 := by
    rintro δ (⟨a, ha, hn⟩ | ⟨⟨e, d⟩, hd, hδ⟩)
    · rw [(transferRows B.D).2.1 a δ (Finsupp.mem_support_iff.mpr hn)]
      exact boundedPart_ordinary ha
    obtain ⟨L, hL, hus⟩ := W.closed B hB e
    have hsmall := ih (B.auxiliary e L) ((coefficientRecursion B.C).1 e) hL
    exact htr B hB e d δ hδ (hsmall.1 d.val (((hus d).1.mp hd).1))
  refine ⟨hall, ?_⟩
  rintro a ⟨δ, hδ, hn⟩
  rw [(transferRows B.D).1 δ a (Finsupp.mem_support_iff.mpr hn)]
  exact hall δ hδ

variable {Q : GlobalKGroup F} (q : GlobalCentralExtension G Q)

/-- The central lifting question for bounded geometric parts. Only a
semisimple class and its geometric part enter, with no basis or levels. -/
def RealizesCentralParts (ζ : q.globalKernel.Character) (S : Finset (Place F)) : Prop :=
  ∀ p : ζ.Part S, BoundedGlobalPart ζ S p →
    ∀ c ∈ p.val, (quotientClass q c).Central → Nonempty (CentralOrigin q c)

variable {q W} {χ : q.globalKernel.Character} {U : GeometricTests χ S}
    {A : DistributionBasis χ S U} {C : CoefficientFamilies.{0,0,0,0} A} {a : A.Γ}

theorem MeasuredSystem.central_zero
    (L : MeasuredSystem W C a rationalComponentRatio unipotentBounded)
    (htr : ∀ B ∈ W.cases, ∀ e, PreservesBoundedParts (B.C.proper.aux e))
    (hl : RealizesCentralParts q χ S) (hc : CentralΓ q A a)
    (hz : ∀ d, L.sum.weight d = 0) : C.aEndEll a = 0 := by
  by_contra hn
  have hi : C.EllipticInputs := W.elliptic L.ambient
  have ha := ((coefficientRecursion C).2.2.2.2.2.2 hi).2 a hn
  have hp := (boundedParts W htr _ L.ambient).2 a ha
  obtain ⟨O⟩ := hl a.1 hp (A.semisimple a) (A.liesOver a) hc
  exact O.weight_ne_zero L.sum L.hK (hz O.fibre)

end Langlands.Stabilization.Geometric.Descent
