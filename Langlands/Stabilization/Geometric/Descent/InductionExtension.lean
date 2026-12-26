import Langlands.Stabilization.Geometric.Descent.ZExtensionReduction

/-! # The smaller cases after a change of central extension -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H Q R : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {r : GlobalCentralExtension H R}
    {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F}

namespace ZExtensionReduction

variable {l : GlobalCentralExtension H G} {A : EllipticTransport M D E}
    (Z : ZExtensionReduction l A)

/-- Trace expansions and analytic identities at the root and its Levis.
Extraction at the root is derived from the solution. -/
def HasTraceSystem (b : ∀ t, M.Lower t) : Prop :=
  ∃ (L : LeviTraceSystem F S) (i : L.Index), L.pair i = Z.root b ∧
    L.Expansions ∧ L.KernelIdentity ∧ L.WeightedIdentity ∧
    ∀ j, j ≠ i → (L.pair j).Extraction

variable {Z} {b : ∀ t, M.Lower t}

theorem HasTraceSystem.invariant (h : Z.HasTraceSystem b)
    (hlevi : InvariantLeviTransportStatement) (hb : M.IsSolution b) :
    (Z.root b).InvariantIdentity := by
  obtain ⟨L, i, hi, he, hk, hw, hs⟩ := h
  have hall : ∀ j, (L.pair j).Extraction := by
    intro j
    by_cases hji : j = i
    · rw [hji, hi]
      exact Z.extraction hb
    exact hs j hji
  rw [← hi]
  exact ((hlevi L he hk hw hall).2 i).1

theorem reflect_extended (Z : ZExtensionReduction l A)
    (d : D.ΔE) (ha : E.admissibleΔE (A.basis.endoscopic d)) : D.admissibleΔE d := by
  have hn : (D.A d.1).repr (D.B d.1 d.2) ≠ 0 :=
    (EmbeddingLike.map_ne_zero_iff).mpr ((D.B d.1).ne_zero d.2)
  obtain ⟨k, _⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hw := (localization E).2.2 Z.weyl
  have hk : E.admissibleΓ (A.basis.invariant ⟨d.1, k⟩) :=
    (hw.1 _).mpr ((hw.2.1 _).mp ha)
  have hd := (localization D).2.2 A.weyl
  exact (hd.2.1 d).mpr ((hd.1 _).mp (Z.reflect _ hk))

/-- In the quasi-split case the support assertion ascends along the
extension. The ordinary comparison is part of the quasi-split recursion. -/
theorem HasTraceSystem.ascend (h : Z.HasTraceSystem b)
    (hlevi : InvariantLeviTransportStatement) (hb : M.IsSolution b)
    (hg : G.toMultipleGroup.IsQuasiSplit) (hc : (A.left b).EllipticComparison) :
    (A.right b).EllipticComparison := by
  have hI := h.invariant hlevi hb
  have hi := (A.support hb).1
  have hs := ((coefficientRecursion (A.left b)).2.2.2.2.2.2 hi).1
  constructor
  · intro a _ _
    exact DFunLike.congr_fun
      ((coefficientRecursion (A.right b)).2.2.2.2.1 (A.quasi.mp hg) elliptic a.1).1 a.2
  intro hq d hd ha hn
  obtain ⟨e, rfl⟩ := A.basis.endoscopic.surjective d
  have he := Z.reflect_extended e ha
  refine (A.stable hb hI hg e he).symm.trans ?_
  by_cases hm : e ∈ (A.left b).ΔEell
  · exact hc.2 hg e hm he (fun ht => hn ⟨hd, (A.basis.stable_iff e).mpr ht.2⟩)
  exact by_contra fun hz => hm (hs e hz)

end ZExtensionReduction

variable (G) (X : Set (EllipticCase.{0,0,0,0} F))

/-- A presentation of an exceptional case upstairs by a central extension
of an eligible quasi-split inner form downstairs. -/
def QuasiSplitLift (e : EllipticCase.{0,0,0,0} F) : Prop :=
  ∃ (B B' : GlobalKGroup F) (p : GlobalCentralExtension B B')
    (χ : p.globalKernel.Character) (V : GeometricTests χ e.S)
    (C : DistributionBasis χ e.S V) (N : CoefficientSystem.{0,0,0,0} F)
    (A : EllipticTransport N C e.basis) (l : GlobalCentralExtension e.group B)
    (Z : ZExtensionReduction (q := p) (r := e.projection) l A) (b : ∀ t, N.Lower t),
    QuasiSplitCase B G ∧ (⟨B, B', p, χ, e.S, V, C, A.left b⟩ : EllipticCase F) ∈ X ∧
    N.IsSolution b ∧ Z.HasTraceSystem b ∧ e.coefficients = A.right b

variable {G X} {Y : Set (EllipticCase.{0,0,0,0} F)}

theorem QuasiSplitLift.compare {e : EllipticCase.{0,0,0,0} F} (h : QuasiSplitLift G X e)
    (hlevi : InvariantLeviTransportStatement) (ih : InductionHypothesis G X) :
    e.coefficients.EllipticComparison := by
  obtain ⟨B, B', p, χ, V, C, N, A, l, Z, b, hs, hx, hb, ht, he⟩ := h
  rw [he]
  exact ht.ascend hlevi hb hs.2.1 (ih _ hx (Or.inr hs))

/-- Use the original induction hypothesis after replacing the ambient group
by an extension. Only the exceptional branch can require a lift. -/
theorem InductionHypothesis.extension (ih : InductionHypothesis G X)
    (hlevi : InvariantLeviTransportStatement) (l : GlobalCentralExtension H G)
    (hdim : ∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension)
    (hsmall : ∀ e ∈ Y, StrictlySmaller e.group H → e ∈ X)
    (hstar : ∀ e ∈ Y, QuasiSplitCase e.group H → QuasiSplitLift G X e) :
    InductionHypothesis H Y := by
  intro e he hs
  rcases hs with hs | hs
  · apply ih e (hsmall e he hs)
    left
    intro i j
    obtain ⟨k, rfl⟩ := l.bijective.surjective j
    rw [← hdim]
    exact hs i k
  exact (hstar e he hs).compare hlevi ih

end Langlands.Stabilization.Geometric.Descent
