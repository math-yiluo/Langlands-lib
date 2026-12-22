import Langlands.Stabilization.Elliptic.SL2.TransportedOrbitalData
import Langlands.Stabilization.Elliptic.SL2.MeasuresCancellation
import Langlands.Stabilization.Elliptic.SL2.AdelicLocusTransport

/-! # Transport and cancellation of centralizer measures for the regular elliptic sum of SL₂ -/

namespace Langlands.Stabilization.Elliptic.SL2

set_option autoImplicit false

/-- Every point of the adelic locus of a trace is conjugate under `GL₂(𝔸_F)` to the
diagonal image of each torus point of that trace. -/
theorem transportersExist {F : Type} [Field F] [NumberField F]
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) : TransportersExist I :=
  fun v x hx => (exists_transports_of_mem_adelicLocus I v.1 v.2 x hx).imp fun _ hg =>
    (transports_base_iff (v := v)).mp hg

/-- There are orbital data with the transported measures at every class, and for a fixed
ambient measure the volume times the integral is independent of the torus measures and
of all choices of representatives. -/
theorem measures : MeasuresStatement :=
  measuresStatement_of fun _ _ _ _ I dg V => exists_transported (transportersExist I) dg V

end Langlands.Stabilization.Elliptic.SL2
