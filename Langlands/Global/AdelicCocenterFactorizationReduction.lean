import Langlands.Global.AdelicCocenterFactorization
import Langlands.Global.FiniteCocenterSurjectivity
import Langlands.Global.TorusInfiniteDensity
import Langlands.Global.SimilitudeNormMultiplierGeometry
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Reductive.ConnectedFibreLocusFibres

/-! # The adelic factorization of the cocenter from its local inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

/-- If the rational points of `T` are dense at infinity, an open adelic homomorphism to `T`
meets every rational coset at infinity. -/
theorem exists_infinite_mul_image_of_denseRange (F : Type) [Field F] [NumberField F]
    (G T : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffine T.X.left]
    (f : G ⟶ T)
    (hdense : DenseRange (fun d : RationalGroupPoints F T => infinite F T (rational F T d)))
    (hopen : IsOpenMap (map F G T f)) (y : InfiniteAdelicGroupPoints F T) :
    ∃ d : RationalGroupPoints F T, ∃ b : InfiniteAdelicGroupPoints F G,
      y = infinite F T (rational F T d) * infiniteMap F G T f b := by
  let q := infiniteMap F G T f
  have hq : IsOpen (Set.range q) := by
    rw [← Set.image_univ]
    exact isOpenMap_infiniteMap F G T f hopen _ isOpen_univ
  let S := (fun z : InfiniteAdelicGroupPoints F T => z⁻¹ * y) ⁻¹' Set.range q
  have hS : IsOpen S := hq.preimage (continuous_inv.mul continuous_const)
  have hy : y ∈ S := by
    change y⁻¹ * y ∈ Set.range q
    rw [inv_mul_cancel]
    exact ⟨1, q.map_one⟩
  obtain ⟨d, hd⟩ := hdense.exists_mem_open hS ⟨y, hy⟩
  obtain ⟨b, hb⟩ := hd
  change q b = (infinite F T (rational F T d))⁻¹ * y at hb
  exact ⟨d, b, by
    change y = infinite F T (rational F T d) * q b
    rw [hb, mul_inv_cancel_left]⟩

/-- The adelic factorization of the cocenter follows from surjectivity at the finite places and
density of rational points at the infinite places. -/
theorem adelicCocenterFactorization_of_finite_of_infinite
    (hfin : FiniteCocenterSurjectivityStatement) (hdens : TorusInfiniteDensityStatement) :
    AdelicCocenterFactorizationStatement := by
  intro F _ _ G D _ d hG hd hD C _ q hC hq y
  have hrep : (SubgroupFunctor.range d).IsRepresentedBy d := hd.2 ▸ hd.isRepresentedBy
  let : Smooth G.X.hom := hG.smooth
  let : Smooth C.X.hom := hC.smooth
  let : QuasiCompact q.hom.hom.left := inferInstance
  let : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hD.isSemisimple.isConnectedReductive.smooth
  let : Surjective q.hom.hom.left := hq.2.1
  have hK : IsConnectedReductive (kernel q) :=
    (IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hD).isSemisimple.isConnectedReductive
  have : GeometricallyConnected (kernel q).X.hom := by
    let := hK.smooth
    let := hK.isAffineHom
    exact (ConnectedFibreLocus.geometricallyConnected_iff_connectedSpace (kernel q)).mpr
      hK.connectedSpace
  have : GeometricallyConnected q.hom.hom.left :=
    geometricallyConnected_of_geometricallyConnected_kernel q
  have hopen : IsOpenMap (map F G C q) := isOpenMap_of_smooth_surjective_geometricallyConnected q
  exact exists_mul_map_inv_mem_rationalSubgroup F G q hopen (hfin F G D d hG hd hD C q hC hq)
    (exists_infinite_mul_image_of_denseRange F G C q (hdens F C hC) hopen) y

end Langlands.Global.AdelicGroupPoints
