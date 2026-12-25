import Langlands.Stabilization.Geometric.CentralUnitCharacter
import Langlands.Stabilization.Geometric.CentralCharacterConventionProof
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Global.AdelicLocalDensity
import Langlands.GroupScheme.AffinePointClosedImmersion

/-!
# Proof of the triviality of the central character on rational central units

The helpers `GlobalCentralTorus.Character.character_truncate`,
`GlobalCentralTorus.Character.prod_atPlace_eq_one`, `GlobalCentralTorus.toPlacePoints_rationalAt`
and `affinePointsTarget_atPlace_rational` come from the module
`Langlands.Stabilization.Geometric.CentralCharacterConventionProof`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric
variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalCentralTorus
variable (Z : GlobalCentralTorus G)

/-- If `S` contains every archimedean place, the levels `K` are hyperspecial outside `S`, and the
rational point `z` of the common torus is a central unit, then at every place outside `S` the
coordinate of the diagonal adelic point of `z` lies in a compact subgroup. -/
theorem atPlace_rational_mem_compact_of_centralUnits {S : Finset (Place F)}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (i : G.Index)
    {K : Descent.Levels (G.component i).G} (hK : Descent.HyperspecialOutside S K)
    {z : rationalPoints Z.Z.toGrp} (hz : z ∈ Descent.centralUnits S (Z.embed i) K) :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    ∀ v ∉ S, ∃ U : Subgroup (PlaceGroupPoints F Z.Z.toGrp v),
      IsCompact (U : Set (PlaceGroupPoints F Z.Z.toGrp v)) ∧
        AdelicGroupPoints.atPlace F Z.Z.toGrp v (AdelicGroupPoints.rational F Z.Z.toGrp
          (GaloisPointComparison.rationalCoeffEquiv F Z.Z.toGrp z)) ∈ U := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  intro v hv
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  have : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  have hcK : IsCompact (K v : Set (PlaceGroupPoints F (G.component i).G v)) := by
    cases v with
    | inl w => exact (hv (hS w)).elim
    | inr v => exact (hK v hv).maximalCompact.1
  let ψ := affinePointsTarget Z.Z.toGrp (Z.embed i) (placeCompletion F v)
  have hψ : Topology.IsClosedEmbedding ψ :=
    GroupScheme.isClosedEmbedding_affinePointsTarget _ _ _ (Z.embed i)
  refine ⟨(K v).comap ψ, hψ.isCompact_preimage hcK, ?_⟩
  change ψ _ ∈ K v
  rw [affinePointsTarget_atPlace_rational]
  exact hz v hv

/-- The product over `S` of the local characters of an automorphic character `ζ`, trivial on the
bounded local points outside `S`, is one on the image at the places of `S` of a rational central
unit. -/
theorem onPlaces_rationalAt_centralUnits (ζ : Z.Character) {S : Finset (Place F)}
    (hζ : ζ.TrivialOnBoundedOutside S)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (i : G.Index)
    {K : Descent.Levels (G.component i).G} (hK : Descent.HyperspecialOutside S K)
    {z : rationalPoints Z.Z.toGrp} (hz : z ∈ Descent.centralUnits S (Z.embed i) K) :
    ζ.onPlaces S (Z.rationalAt S z) = 1 := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  change ∏ v : S, ζ.atPlace v.val (Z.toPlacePoints v.val (Z.rationalAt S z v)) = 1
  simp only [Z.toPlacePoints_rationalAt]
  rw [Finset.prod_coe_sort S (fun v => ζ.atPlace v (AdelicGroupPoints.atPlace F Z.Z.toGrp v
    (AdelicGroupPoints.rational F Z.Z.toGrp
      (GaloisPointComparison.rationalCoeffEquiv F Z.Z.toGrp z))))]
  exact ζ.prod_atPlace_eq_one hζ _ (ζ.principal _)
    (Z.atPlace_rational_mem_compact_of_centralUnits hS i hK hz)

end GlobalCentralTorus

/-- Arthur, *A stable trace formula I*, §2, (2.6): an automorphic character of the common
central torus, trivial on the bounded local points outside `S`, has product over `S` equal to one
on every rational central unit. -/
theorem centralUnitCharacter : CentralUnitCharacterStatement.{u} := by
  intro F _ _ G Z ζ S hζ hS i K hK z hz
  exact Z.onPlaces_rationalAt_centralUnits ζ hζ hS i hK hz

end Langlands.Stabilization.Geometric
