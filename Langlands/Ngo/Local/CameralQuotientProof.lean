import Langlands.Ngo.Local.CameralQuotient
import Langlands.Ngo.Local.CameralSplittingProof
import Langlands.Ngo.Local.TameWeilQuotientProof

/-! # Proof of the component map on the generic cameral torus -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme CommutativeAlgebra.NormalizedCover

universe u v

set_option maxHeartbeats 140000 in
theorem cameralQuotient : CameralQuotientStatement.{u,v} := by
  intro K _ _ D hb a _ _ hrank hn x h π
  have := (weylOrderUnit K D.I D.X D.Y D.datum D.base hb).1
  have hsplit := cameralSplitting (K := K) (P := D.datum) D.base hb x h
  have hfd : FiniteDimensional (LaurentSeries K) (monodromyField π) := hsplit.choose
  have hg : IsGalois (LaurentSeries K) (monodromyField π) := hsplit.choose_spec.choose
  have hinfo := hsplit.choose_spec.choose_spec
  intro r s hr hs y τ α β σ pull res red ev
  have hbr := hinfo.2.2 a r hr hn
  have hdim : Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a) =
      Nat.card D.datum.weylGroup := by rw [Module.finrank_baseChange, hrank]
  have hpair : ∀ i m n, D.datum.flip.toPerfPair (β i m) (α i n) =
      D.datum.flip.toPerfPair m n := by
    intro i m n
    change D.datum.toLinearMap ((π i).val.weightEquiv n) (((π i)⁻¹).val.coweightEquiv m) =
      D.datum.toLinearMap n m
    rw [(π i).val.toLinearMap_weightEquiv]
    change D.datum.toLinearMap n (((π i)⁻¹ * π i).val.coweightEquiv m) = _
    rw [inv_mul_cancel]
    rfl
  have hq := tameWeilQuotient (cameralAction a) τ y (branchGalois π) π α β
    D.datum.flip.toPerfPair (fun _ _ => rfl) hpair hdim hbr.2.1 hinfo.1 hbr.2.2 hn hinfo.2.1 r s hbr.1 hs
  exact ⟨hfd, hg, hq⟩

end Langlands.Ngo.Local
