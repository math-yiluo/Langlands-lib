import Langlands.Stabilization.Geometric.Descent.TransferDescent

/-! # Descent of extended transfer entries on derived stable coordinates -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.Descent

open Transfer

/-- The implication from regular transfer and test descent to (4.6) of
 Arthur II, with the stable unipotent coordinate in the derived image. -/
def ExtendedTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G H Q G' H' Q' K : GlobalKGroup F}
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
    {E : DistributionBasis ξ S V} {B : DerivedBasis D'} {M : TestTransfer A A'}
    {N : TestTransfer D E} {C : DerivedChange B E} (P : RegularData J L M N C)
    {p : χ.Part S} (R : J.GermTransport A D .ordinary)
    (hs : Subsingleton (LocalRationalComponents x)) (hB : R.BasisOn (J.ordinaryFamily A p))
    (a : ↥(D.ΓunipAt k)), A.admissibleΓ (adjoin R hs hB a) →
    ∀ (R' : L.GermTransport A' D' .stable) (b : ↥B.labels) (e : ↥A'.Δ),
      A'.endoscopic e.val = R'.stable b.val →
      (∀ i, N.image (RegularData.lowerLabel C b) = some i → ζ.IsUnipotentPart S i.1) →
      M.entry e (adjoin R hs hB a) = P.r.limit * N.entry (RegularData.lowerLabel C b) a.val

end Langlands.Stabilization.Geometric.Descent
