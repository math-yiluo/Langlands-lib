import Langlands.Endoscopy.Weighted.FacetKPApartment
import Langlands.Endoscopy.Weighted.FacetJumpReflectionProof
import Langlands.Endoscopy.Weighted.FacetTameSplitPoint
import Langlands.GroupScheme.Absolute.SplitTorusDynamicDescent
import Langlands.GroupScheme.Rational.EvenChainFieldBaseChange
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Recognizing an apartment by grading over a tame extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Geometry.Building Langlands.GroupScheme.GaloisPointComparison
open ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj ValuativeRel RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace SplitApartment

section Grading

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d : ℕ} {c : Lie.FiniteCoordinates G d}
  {ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {Bd : KPBuildingDatum G} {hP : Bd.base.SatisfiesApartmentAxioms}
  {hL : (kpLieFiltration Bd hP).IsAdjointCompatible}

/-- Every rational-depth lattice at the point is stable under the
projectors for the indicated cocharacter. -/
def Graded {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {d : ℕ} {Bd : KPBuildingDatum G} {hP : Bd.base.SatisfiesApartmentAxioms}
    (c : Lie.FiniteCoordinates G d) (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hL : (kpLieFiltration Bd hP).IsAdjointCompatible) (y : Bd.base.ReducedBuilding) : Prop :=
  ∀ q : ℚ, StableUnderWeightParts c ψ fun Z =>
    (GenericLie.equiv 𝒪[F] G).symm Z ∈ (kpLieFiltration Bd hP).lieFiltrationOnBuilding hL y q

local notation "L" => kpLieFiltration Bd hP

private theorem filtration_le_of_graded {y z : Bd.base.ReducedBuilding}
    (hy : Graded c ψ hL y) (hz : Graded c ψ hL z)
    {u : rationalPoints G} (hu : u ∈ (Dynamic.unipotent ψ).carrier (Over.mk (𝟙 _)))
    (he : u • y = z) (q : ℚ) :
    (L).lieFiltrationOnBuilding hL y q ≤ (L).lieFiltrationOnBuilding hL z q := by
  let E := GenericLie.equiv 𝒪[F] G
  let p := fun x : Bd.base.ReducedBuilding => fun X : RationalLie.Space G =>
    E.symm X ∈ (L).lieFiltrationOnBuilding hL x q
  intro X
  obtain ⟨Y, rfl⟩ := E.symm.surjective X
  refine graded_subset_of_unipotent c ψ hu (p y) (p z) (hy q) (hz q) ?_ ?_ ?_ Y
  · unfold p
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro A B hA hB
    unfold p
    rw [map_add]
    exact Submodule.add_mem _ hA hB
  · intro A hA
    unfold p
    rw [← he, ← map_adjoint_lieFiltrationOnBuilding]
    exact Submodule.mem_map.2 ⟨E.symm A, hA, rfl⟩

/-- A matrix unipotent for the grading cannot relate two distinct graded
points. Project each inclusion of lattices back to every diagonal block. -/
theorem eq_of_graded
    (hsep : ∀ y z, (∀ q : ℚ, (L).lieFiltrationOnBuilding hL y q =
      (L).lieFiltrationOnBuilding hL z q) → y = z)
    {y z : Bd.base.ReducedBuilding} (hy : Graded c ψ hL y) (hz : Graded c ψ hL z)
    {u : rationalPoints G} (hu : u ∈ (Dynamic.unipotent ψ).carrier (Over.mk (𝟙 _)))
    (he : u • y = z) : y = z := by
  exact hsep y z fun q => le_antisymm (filtration_le_of_graded hy hz hu he q)
    (filtration_le_of_graded hz hy (Subgroup.inv_mem _ hu) (by rw [← he, inv_smul_smul]) q)

/-- Moving a point and its cocharacter simultaneously preserves grading. -/
theorem graded_smul_iff [LocallyOfFiniteType G.X.hom] (g : rationalPoints G)
    (y : Bd.base.ReducedBuilding) :
    Graded c (ψ ≫ (G.innerIso g).hom) hL (g • y) ↔ Graded c ψ hL y := by
  let E := GenericLie.equiv 𝒪[F] G
  let f := GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g)
  have ht (q : ℚ) (X : Additive (lieKernel G F)) :
      E.symm (f X) ∈ (kpLieFiltration Bd hP).lieFiltrationOnBuilding hL (g • y) q ↔
      E.symm X ∈ (kpLieFiltration Bd hP).lieFiltrationOnBuilding hL y q := by
    rw [← map_adjoint_lieFiltrationOnBuilding, mem_map_genericAdjoint]
    change GenericLie.adjoint 𝒪[F] g⁻¹ (GenericLie.adjoint 𝒪[F] g (E.symm X)) ∈ _ ↔ _
    rw [genericAdjoint_inv_apply]
  constructor
  · intro h q m Z hZ
    apply (ht q _).mp
    have h' := h q m _ ((ht q Z).mpr hZ)
    unfold f at h'
    rw [Lie.FiniteCoordinates.weightPart_adjoint_innerIso] at h'
    exact h'
  · intro h q m Z hZ
    let X := GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g⁻¹) Z
    have he : f X = Z := by
      unfold f X
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        Module.End.one_apply]
    rw [← he] at hZ ⊢
    have h' := (ht q _).mpr (h q m X ((ht q X).mp hZ))
    unfold f
    rw [Lie.FiniteCoordinates.weightPart_adjoint_innerIso]
    exact h'

/-- A cocharacter of the apartment torus grades each apartment point. -/
theorem graded_apartmentMap (ν : cocharacterLattice Bd.base.S)
    (x : Bd.base.Apartment) :
    Graded c (CommGroupScheme.groupHom ν ≫ Bd.base.i) hL (Bd.base.apartmentMap x) := by
  intro q m Z hZ
  rw [lieFiltrationOnBuilding_apartmentMap] at hZ ⊢
  exact kpLieFiltration_weightPart Bd hP ν c x q m hZ

end Grading

section Descent

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {hG : IsConnectedReductive G}
  {𝔅 : KPBuildingAssignment.{u}} {e : ℕ}
  {ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)}
  {emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG}
  (hemb : 𝔅.IsTameDescentEmbedding F l G hG e ρ emb)

local notation "B₀" => (𝔅.datum F G hG)
local notation "B₁" => (𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG))

variable {hPl : (𝔅.datum l (baseChanged F l G)
    (isConnectedReductive_baseChanged F l G hG)).base.SatisfiesApartmentAxioms}
  {hL : (kpLieFiltration (𝔅.datum l (baseChanged F l G)
    (isConnectedReductive_baseChanged F l G hG)) hPl).IsAdjointCompatible}
  {d : ℕ} {c : Lie.FiniteCoordinates (baseChanged F l G) d}

include hemb in
/-- The image of the original apartment is graded for every extended
cocharacter of its torus, by the apartment clause of tame descent. -/
theorem graded_emb_apartmentMap
    (ν : cocharacterLattice (B₀).base.S) (x : (B₀).base.Apartment) :
    Graded c (Dynamic.baseChangeCocharacter (baseMap F l)
      (CommGroupScheme.groupHom ν ≫ (B₀).base.i)) hL (emb ((B₀).base.apartmentMap x)) := by
  have : Smooth (baseChanged F l G).X.hom := (isConnectedReductive_baseChanged F l G hG).smooth
  obtain ⟨g, f, a, hf, ha, _⟩ := hemb.apartments 1
  rw [map_one, innerIso_one_hom, Category.comp_id] at hf
  have hx : emb ((1 : rationalPoints G) • (B₀).base.apartmentMap x) =
      g • (B₁).base.apartmentMap (a x) := ha x
  rw [one_smul] at hx
  let ν' := cocharacterLattice.baseChange (baseMap F l) (B₀).base.S ν
  have hψ : Dynamic.baseChangeCocharacter (baseMap F l)
      (CommGroupScheme.groupHom ν ≫ (B₀).base.i) =
      (CommGroupScheme.groupHom (ν' ≫ f) ≫ (B₁).base.i) ≫ ((baseChanged F l G).innerIso g).hom := by
    rw [Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic,
      ← hf, Category.assoc]
    rfl
  rw [hx, hψ, graded_smul_iff]
  exact graded_apartmentMap _ _

include hemb in
/-- Genericity is required only over the ground field. A graded image over
the extension forces the original point into the original apartment. -/
theorem exists_apartmentMap_of_graded_emb
    (hP : (B₀).base.SatisfiesApartmentAxioms)
    (hsep : ∀ y z, (∀ q : ℚ, (kpLieFiltration B₁ hPl).lieFiltrationOnBuilding hL y q =
      (kpLieFiltration B₁ hPl).lieFiltrationOnBuilding hL z q) → y = z)
    {ν : cocharacterLattice (B₀).base.S}
    (hν : IsGenericCocharacter (B₀).base.i ν) (z : 𝔅.building F G hG)
    (hz : Graded c (Dynamic.baseChangeCocharacter (baseMap F l)
      (CommGroupScheme.groupHom ν ≫ (B₀).base.i)) hL (emb z)) :
    ∃ x : (B₀).base.Apartment, (B₀).base.apartmentMap x = z := by
  obtain ⟨u, hu, x, he⟩ := Chart.exists_unipotent_apartmentMap hP z ν hν
  have hu' : rationalExtend F l G u ∈ (Dynamic.unipotent
      (Dynamic.baseChangeCocharacter (baseMap F l) (CommGroupScheme.groupHom ν ≫ (B₀).base.i))).carrier
        (Over.mk (𝟙 _)) := by
    rw [Dynamic.unipotent_baseChange, rationalExtend_eq_baseChangeBasePoint]
    exact baseChangeBasePoint_mem_baseChange (F := l) hu
  refine ⟨x, hemb.injective ?_⟩
  apply eq_of_graded hsep (graded_emb_apartmentMap hemb ν x) hz hu'
  rw [← hemb.equivariant, he]

end Descent

end SplitApartment
end Langlands.Endoscopy.Weighted.Facet
