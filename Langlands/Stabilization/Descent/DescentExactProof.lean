import Langlands.Stabilization.Descent.DescentExact
import Langlands.Stabilization.Descent.DescentArrowsProof
import Langlands.Stabilization.Descent.DescentBoundaryProof
import Langlands.Stabilization.Descent.DescentInfinityProof
import Langlands.Stabilization.Descent.DescentProjectionProof
import Langlands.Stabilization.Descent.DescentReverseProof

/-! # Constructing the two maps and identifying image with kernel -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic DescentDiagram

universe u v

/-- The local formulas give the second map and the forward inclusion. The reverse
inclusion can be checked on the underlying homomorphisms using their formulas. -/
private theorem assembleExactDescent {B₁ B₂ B₃ Q U : Type u} [CommGroup B₁] [CommGroup B₂]
    [CommGroup B₃] [CommGroup Q] [CommGroup U] [TopologicalSpace B₁]
    [TopologicalSpace B₂] [TopologicalSpace B₃] [TopologicalSpace Q]
    [IsTopologicalGroup B₁] [IsTopologicalGroup B₂] [IsTopologicalGroup B₃]
    [IsTopologicalGroup Q] (R : DescentDiagram B₁ B₂ B₃) {X : Type v}
    (a : B₁ →ₜ* Q) (b : B₂ →ₜ* Q) (c : B₃ →ₜ* Q) (cls : X → U)
    (triple : X → B₁ × B₂ × B₃) (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (V : Type u)
    (onto : Function.Surjective cls) (hdesc : R.Descends cls triple)
    (hloc : R.LocalFormulas a b c triple Γ V)
    (hrev : ∀ (qInf : U →* R.Infinity) (q₀ : R.Infinity →* Q),
      (∀ r, qInf (cls r) = R.project (triple r)) →
      (∀ q, q₀ (R.project q) = combine a b c q) → q₀.ker ≤ qInf.range) :
    R.ExactDescent a b c cls triple := by
  obtain ⟨qInf, hqInf, uqInf⟩ := hdesc
  obtain ⟨M, K, P, E, diag, reduce, hd, h12, h13, h23, hcomponents⟩ := hloc
  have hcompat := descentArrows.2 V M K Q reduce B₁ B₂ B₃ R a b c h12 h13 h23
  obtain ⟨hfactor, himage⟩ := descentProjection B₁ B₂ B₃ R Q a b c
  obtain ⟨q₀, hq₀, uq₀⟩ := hfactor.mp hcompat
  have hforward : qInf.range ≤ q₀.toMonoidHom.ker := by
    apply descentBoundary.2 V M K P Γ E diag Q reduce U B₁ B₂ B₃ R a b c qInf q₀ hd hq₀
    intro u
    obtain ⟨r, rfl⟩ := onto u
    obtain ⟨d₁, d₂, d₃, g, h₁, h₂, h₃, hc⟩ := hcomponents r
    exact ⟨triple r, d₁, d₂, d₃, g, hqInf r, h₁, h₂, h₃, hc⟩
  obtain ⟨hrange, _, hopen⟩ := himage q₀ hq₀
  have hexact := le_antisymm hforward (hrev qInf q₀.toMonoidHom hqInf hq₀)
  refine ⟨(qInf, q₀), ⟨hqInf, hq₀, hexact, hrange, hopen⟩, ?_⟩
  intro m hm
  exact Prod.ext (uqInf m.1 hm.1) (uq₀ m.2 hm.2.1)

set_option maxHeartbeats 600000 in
/-- Exactness at the three-factor quotient under the representative and lift
hypotheses of VII.7.6–7.7, with an open mapping criterion for the second map. -/
theorem descentExact : DescentExactStatement.{u,v} := by
  intro F _ _ G _ _ T I H S _ _ _ _ _ _ D π e E _ P V A L K W _ κ U Q _ _
    C compact R _ _ _ _ _ _ _ _ a b c hchange hprod hloc hπ hc he heq hZ hT hinj h₃ hlift
  have hdesc := descentInfinity (Gal F) E S H P V A U (Adelic.First T) (∀ v, W v)
    R C hchange hprod
  refine assembleExactDescent R a b c C.cls C.triple (Gal F) V C.onto hdesc hloc ?_
  intro qInf q₀ hqInf hq₀
  refine descentReverse.2 F G T I H S D π e E P V A L K W κ U Q C compact R qInf q₀
    hπ hc he heq hZ hT hinj hqInf h₃ ?_
  intro q hq
  exact hlift q ((hq₀ q).symm.trans hq)

end Langlands.Stabilization.Descent
