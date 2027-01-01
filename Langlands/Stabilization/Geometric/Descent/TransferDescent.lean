import Langlands.Stabilization.Geometric.Descent.TransferLocalization
import Langlands.Stabilization.Geometric.Descent.TransferMatching
import Langlands.Stabilization.Geometric.Descent.TransferRegularFibres

/-! # A regular transfer criterion for extended descent -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

variable {F : Type} [Field F] [NumberField F] {G H Q G' H' Q' K : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {d : LocalDescendant q x k} {j' : G'.Indices S} {l : H'.Index}
    {q' : GlobalCentralExtension G' Q'} {x' : Q'.ComponentPoints S (q'.indicesAt S j')}
    {Z' : GlobalCentralTorus H'} {ζ' : Z'.Character} {χ' : q'.globalKernel.Character}
    {d' : LocalDescendant q' x' (H'.indices S l)}
    {J : JordanSlice d χ ζ} {L : JordanSlice d' χ' ζ'}
    {T : GeometricTests χ S} {U : GeometricTests ζ S} {A : DistributionBasis χ S T}
    {D : DistributionBasis ζ S U} {T' : GeometricTests χ' S} {U' : GeometricTests ζ' S}
    {A' : DistributionBasis χ' S T'} {D' : DistributionBasis ζ' S U'}
    {Z₀ : GlobalCentralTorus K} {ξ : Z₀.Character} {V : GeometricTests ξ S}
    {E : DistributionBasis ξ S V} {B : DerivedBasis D'}

/-- Local regular transfer data together with the global realization
 of the central scalar. The conditions on transfer concern only regular
 samples, with no singular transfer entries prescribed. -/
structure RegularData (J : JordanSlice d χ ζ) (L : JordanSlice d' χ' ζ')
    (M : TestTransfer A A') (N : TestTransfer D E) (C : DerivedChange B E) where
  component : B.i = l
  region : Set (G.Points S)
  localizes : Localizes J A region
  variation : A.LocalVariation .elliptic
  descend : ∀ f ∈ T.adm, T.support f ⊆ region → ∃ t : U.space, OnComponent k t ∧
    J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t
  r : LocalQuotients Z' S l
  η₀ : Place F → ℂˣ
  fibres : RegularFibres J L r η₀
  above : ∀ f ∈ T.adm, T.support f ⊆ region → ∀ g, M.Match f g → fibres.Above A A' f g
  below : ∀ t, OnComponent k t → ∀ v, N.Match t v → ∃ s, C.relates s v ∧
    fibres.Below D D' t s ∧ ∃ s', r.multiplier.Acts s s'
  Y : GroupScheme (Spec (CommRingCat.of F))
  z : rationalPoints Y
  central : CentralMultiplier.{0,0} z η₀
  bounded : BoundedOutside S z
  unramified : ∀ v ∉ S, UnramifiedValue z v (η₀ v)

namespace RegularData

variable {M : TestTransfer A A'} {N : TestTransfer D E} {C : DerivedChange B E}
    (P : RegularData J L M N C)

/-- The stable label used in transfer on the centralizer side. -/
def lowerLabel (C : DerivedChange B E) (b : ↥B.labels) : ↥E.Δ :=
  ⟨(C.label b).val, (C.label b).property.2⟩

/-- Equality on a single localized ordinary test before reading either row. -/
theorem eval (R' : L.GermTransport A' D' .stable) (b : ↥B.labels) (e : ↥A'.Δ)
    (he : A'.endoscopic e.val = R'.stable b.val) (f : T.space) (hf : f ∈ T.adm)
    (hΩ : T.support f ⊆ P.region) (t : U.space) (ht : OnComponent k t)
    (hg : J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t) :
    form A (M.image e) f = P.r.limit * form D (N.image (lowerLabel C b)) t := by
  obtain ⟨g, hfg⟩ := M.total f
  obtain ⟨v, htv⟩ := N.total t
  obtain ⟨s, hsv, hs, hm⟩ := P.below t ht v htv
  rw [← M.eval f g hfg e, he, ← N.eval t v htv,
    P.fibres.singular P.central P.bounded P.unramified (P.above f hf hΩ g hfg) hs hg B
      P.component R' hm b.val b.property, C.eval b s v hsv]
  rfl

end RegularData
end Langlands.Stabilization.Geometric.Descent.Transfer
