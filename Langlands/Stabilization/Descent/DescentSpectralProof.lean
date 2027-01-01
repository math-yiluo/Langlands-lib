import Langlands.Stabilization.Descent.DescentSpectral
import Langlands.Stabilization.Descent.TripletDescentProof
import Langlands.Stabilization.Spectral.Theorem.ClosingProof

/-! # Applying the spectral theorem to the finite geometric residual -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

universe v w v' w' u r t z

theorem descentSpectral : DescentSpectralStatement.{v,w,v',w',u,r,t,z} := by
  intro hres F _ _ C h
  have R (V) (hr : C.ram ⊆ V) :=
    hres (C.level V hr).P (C.level V hr).j (h.descent V hr)
  have red : C.Reduced := fun V hr => (R V hr).2.1
  have fin : C.FiniteResidual := fun V hr => (R V hr).1
  have hglobal := (Spectral.Theorem.closing.{v,w,v',w',u,r,t,z} tripletDescent (F := F)).1
    (C.situation red) (h.spectral red fin)
  refine ⟨fin, red, hglobal, ?_⟩
  intro V hr
  exact (R V hr).2.2.2.2.mp (fun O _ => (hglobal.2.2.2 V hr).2 O)

end Langlands.Stabilization.Descent
