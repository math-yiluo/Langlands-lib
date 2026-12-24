import Langlands.Geometry.Building.KPLieFiltrationOnBuilding
import Langlands.Geometry.Building.KPMoyPrasadLieGradedActionProof
import Langlands.Geometry.Building.KPMoyPrasadEquivarianceTransport
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransportProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOrderProof
import Langlands.Geometry.Building.KPCentralizerModelProof
import Langlands.Geometry.Building.KPAffineRootGroupModelProof
import Langlands.Geometry.Building.TorusFiltration.OrderProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # The constructed Moy–Prasad Lie lattices descend to the reduced building

For `P : ParahoricBuildingData G` satisfying the apartment axioms, the constructed lattices
`𝔤_{x,r}` (`P.lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder hP`)
satisfy `IsAdjointCompatible` (Kaletha–Prasad §13.3.4 on the apartment):

* `map_adjoint_moyPrasadLie_normalizer`: `Ad(n) 𝔤_{x,r} = 𝔤_{n • x, r}` for `n ∈ N(F)`, since
  conjugation by `n` and by `n⁻¹` extend to homomorphisms between the models `𝒢_{x,r}` and
  `𝒢_{n • x, r}`;
* `sharpFixer_le_minimalCongruentMoyPrasad_zero`: `G(F)^♯_x ⊆ P_{x,0}`, and `P_{x,0}` stabilizes
  every `𝔤_{x,r}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- If `g • [x] = [x']` in the reduced building, the inner automorphism `Int(g)` maps `[x]` to
`[x']` in the chart sense: its chart is left translation by `g`, with `c = g` and the identity
affine map. -/
theorem automorphismMapsPoint_innerIso {g : rationalPoints G} {x x' : P.Apartment}
    (hg : g • P.apartmentMap x = P.apartmentMap x') :
    P.AutomorphismMapsPoint (G.innerIso g) x x' := by
  refine ⟨g, AffineEquiv.refl ℝ _, MulAction.toPerm g, ?_, hg⟩
  rw [rationalPoints_map_innerIso]
  exact KPApartmentData.IsChartIso.smul P.apartment g

/-- **Normalizer transport of the model lattices.** For `n ∈ N(F)`, `Ad(n) 𝔤_{x,r} = 𝔤_{n • x, r}`
for the lattices `𝔤_{x,r} = Lie(𝒢_{x,r})` of the chosen models. -/
theorem map_adjoint_moyPrasadLie_normalizer (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (n : normalizerPoints P.i) (x : P.Apartment) (r : ℝ≥0) :
    (P.moyPrasadLie hG hP h x r).map (GenericLie.adjoint 𝒪[F] (n : rationalPoints G)) =
      P.moyPrasadLie hG hP h (n • x) r := by
  have hθ : P.AutomorphismMapsPoint (G.innerIso (n : rationalPoints G)) x (n • x) :=
    P.automorphismMapsPoint_innerIso (P.apartment.apartmentMap_smul n x).symm
  have hL := moyPrasadUnramifiedLiftTransport F G P hP _ x (n • x) hθ
    P.unramifiedApartmentLift.1 P.unramifiedApartmentLift.1
    P.unramifiedApartmentLift.2 P.unramifiedApartmentLift.2
  obtain ⟨φ, ψ⟩ := P.moyPrasadModel_homs_of_unramified hG hP h hL r
  have hAd : GenericLie.adjoint 𝒪[F] (n : rationalPoints G) =
      GenericLie.map 𝒪[F] (G.innerIso (n : rationalPoints G)).hom :=
    LinearMap.ext fun X => (GenericLie.map_innerIso _ X).symm
  rw [hAd]
  refine le_antisymm φ.map_lieLattice_le ?_
  intro Y hY
  refine ⟨GenericLie.map 𝒪[F] (G.innerIso (n : rationalPoints G)).inv Y,
    ψ.map_lieLattice_le (Submodule.mem_map_of_mem hY), ?_⟩
  rw [← GenericLie.map_comp, Iso.inv_hom_id, GenericLie.map_id]

/-- `G(F)^♯_x ⊆ P_{x,0}`: at depth zero `P_{x,0}` is the parahoric `Z(F)^0 G(F)^♯_x`. -/
theorem sharpFixer_le_minimalCongruentMoyPrasad_zero (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) : P.sharpFixer {x} ≤ P.minimalCongruentMoyPrasad h x 0 := by
  change P.sharpFixer {x} ≤ (P.minimalCongruentCentralizerFiltration h).moyPrasad x 0
  rw [(P.minimalCongruentCentralizerFiltration h).moyPrasad_zero]
  exact P.sharpFixer_le_parahoric {x}

end Langlands.Geometry.Building.ParahoricBuildingData

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- **KP §13.3.4 on the apartment.** The constructed Moy–Prasad Lie lattices
`𝔤_{x,r} = Lie(𝒢_{x,r})` are transported by the normalizer of the maximal split torus and
stabilized by every `G(F)^♯_x`, so they descend to the reduced building. -/
theorem lieFiltrationData_isAdjointCompatible (P : ParahoricBuildingData G)
    (hP : P.SatisfiesApartmentAxioms) :
    (P.lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder
      hP).IsAdjointCompatible := by
  have h : P.MinimalCongruentCentralizerOrder := minimalCongruentCentralizerOrder F G P
  have hspan := fun x => moyPrasadLieSpan F G P moyPrasadModel centralizerModel
    affineRootGroupModel minimalCongruentOrder hP h x
  refine ⟨fun n x r => ?_, fun x => ?_⟩
  · rw [← hspan, ← hspan]
    exact P.map_adjoint_moyPrasadLie_normalizer moyPrasadModel hP h n x r
  · exact (P.sharpFixer_le_minimalCongruentMoyPrasad_zero h x).trans
      (P.minimalCongruentMoyPrasad_le_filtrationStabilizer moyPrasadModel hP h x centralizerModel
        affineRootGroupModel minimalCongruentOrder)

end Langlands.Geometry.Building
