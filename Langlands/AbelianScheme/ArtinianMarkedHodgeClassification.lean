import Langlands.AbelianScheme.RationalHodgeMorphismLifting
import Langlands.AbelianScheme.ArtinianDeRhamSpecialization
import Langlands.AbelianScheme.ArtinianHodgeSummandRealization
import Mathlib.RingTheory.LocalRing.Module

/-! # Lifted Hodge steps and reduced rational markings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B C : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  (W : Scheme.AffineOpenCover.{u} C.X.left) [Finite U.I₀] [Finite V.I₀] [Finite W.I₀]

local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
local notation "C₀" => quotientBaseChange I C

/-- The first Hodge step on a finite affine cover is complemented. -/
theorem isComplemented_hodgeF1 : IsComplemented (hodgeF1 A.X.hom U) := by
  let π := toStructureH1 A.X.hom U
  obtain ⟨_, hπ, _, _, _, hFree⟩ := artinianHodgeExact R A U
  let := hFree
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let p : Module.End R (H1 A.X.hom U) := 1 - s.comp π
  have hcomp (x : structureH1 A.X.hom U) : π (s x) = x := LinearMap.congr_fun hs x
  have hp : LinearMap.IsProj (hodgeF1 A.X.hom U) p := by
    constructor
    · intro x
      rw [← ker_toStructureH1]
      change π (x - s (π x)) = 0
      rw [map_sub, hcomp, sub_self]
    · intro x hx
      have hx' : π x = 0 := by
        change x ∈ hodgeF1 A.X.hom U at hx
        rw [← ker_toStructureH1] at hx
        exact hx
      change x - s (π x) = x
      rw [hx', map_zero, sub_zero]
  exact ⟨p.ker, hp.isCompl⟩

variable [IsLocalRing (R ⧸ I)]

include hI in
/-- On any finite affine cover, the preimage of the reduced Hodge step is the
sum of the original step and the ideal times cohomology. -/
theorem quotientPullbackH1_mem_hodge_iff_of_squareZero (z : H1 A.X.hom U) :
    scalarPullbackH1 A.X.hom (R ⧸ I) U z ∈
      hodgeF1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U) ↔
    z ∈ hodgeF1 A.X.hom U ⊔ I • (⊤ : Submodule R (H1 A.X.hom U)) := by
  have hk (x : H1 A.X.hom U) : scalarPullbackH1 A.X.hom (R ⧸ I) U x = 0 ↔
      x ∈ I • (⊤ : Submodule R (H1 A.X.hom U)) := by
    rw [← deRhamH1QuotientEquiv_one_tmul hI A U x, LinearEquiv.map_eq_zero_iff]
    exact Langlands.Algebra.IdealTensorRelation.one_tmul_eq_zero_iff I x
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := quotientPullClosedForms_surjective A U I b
    let y := closedFormClass A.X.hom U a
    have hh : scalarPullbackH1 A.X.hom (R ⧸ I) U (z - y) = 0 := by
      change scalarPullbackH1 A.X.hom (R ⧸ I) U (z - closedFormClass A.X.hom U a) = 0
      rw [map_sub, scalarPullbackH1_closedFormClass, ha, hb, sub_self]
    exact Submodule.mem_sup.mpr ⟨y, ⟨a, rfl⟩, z - y, (hk _).mp hh, by rw [add_comm, sub_add_cancel]⟩
  · intro hz
    obtain ⟨y, ⟨a, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, (hk w).mpr hw, add_zero, scalarPullbackH1_closedFormClass]
    exact ⟨_, rfl⟩

/-- The complemented lifts of the first Hodge step of the reference scheme. -/
abbrev LiftedHodgeSummands := {M : Submodule R (H1 B.X.hom V) //
  IsComplemented M ∧ M ⊔ I • ⊤ = hodgeF1 B.X.hom V ⊔ I • ⊤}

/-- A rational marking carries the Hodge step of a lift into the space of
complemented Hodge summands of the reference cohomology. -/
def markedHodgeLift (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    LiftedHodgeSummands (I := I) V := by
  let F := deRhamRationalPullbackEquiv hI U V e
  let E := Submodule.orderIsoMapComap F
  let K : Submodule R (H1 A.X.hom U) := I • ⊤
  let L : Submodule R (H1 B.X.hom V) := I • ⊤
  refine ⟨markedHodgeF1 hI U V e, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := isComplemented_hodgeF1 U
    exact ⟨E.symm N, E.symm.isCompl hN⟩
  · have hKL : E L = K := by
      change L.map F.toLinearMap = K
      dsimp only [L, K]
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr F.surjective]
    have hKL' : E.symm K = L := by rw [← hKL, E.symm_apply_apply]
    change E.symm (hodgeF1 A.X.hom U) ⊔ L = hodgeF1 B.X.hom V ⊔ L
    calc
      _ = E.symm (hodgeF1 A.X.hom U ⊔ K) := by rw [E.symm.map_sup, hKL']
      _ = _ := by
        ext z
        change F z ∈ hodgeF1 A.X.hom U ⊔ K ↔ z ∈ hodgeF1 B.X.hom V ⊔ L
        rw [← quotientPullbackH1_mem_hodge_iff_of_squareZero hI U,
          ← quotientPullbackH1_mem_hodge_iff_of_squareZero hI V]
        constructor
        · intro hz
          have hx := deRhamRationalPullback_maps_reducedHodge hI V U e.inv (F z) hz
          change scalarPullbackH1 B.X.hom (R ⧸ I) V (F.symm (F z)) ∈ _ at hx
          rwa [LinearEquiv.symm_apply_apply] at hx
        · exact deRhamRationalPullback_maps_reducedHodge hI U V e.hom z

omit [IsArtinianRing R] [Algebra ℚ R] in
private theorem finite_free_of_isCompl {H : Type u} [AddCommGroup H] [Module R H]
    [Module.Finite R H] [Module.Free R H] {M N : Submodule R H} (h : IsCompl M N) :
    Module.Finite R M ∧ Module.Free R M := by
  let p := M.projectionOnto N h
  have hp (x : M) : p (M.subtype x) = x := M.projectionOnto_apply_left h x
  let : Module.Finite R M := Module.Finite.of_surjective p (fun x => ⟨M.subtype x, hp x⟩)
  let : Module.Projective R M := Module.Projective.of_split M.subtype p (LinearMap.ext hp)
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

omit [IsLocalRing (R ⧸ I)] in
/-- Every complemented lift of the Hodge step is realized with an integral
marking, viewed here as a rational marking. -/
theorem exists_markedHodgeLift (hm : IsLocalRing.maximalIdeal R * I = ⊥)
    (M : LiftedHodgeSummands (I := I) V) :
    ∃ (X : AbelianScheme (Spec (CommRingCat.of R)))
      (e : quotientBaseChange I X ≅ B₀)
      (T : Scheme.AffineOpenCover.{u} X.X.left) (hT : Finite T.I₀),
      let := hT
      markedHodgeF1 hI T V ((rationalization (Spec (CommRingCat.of (R ⧸ I)))).mapIso e) = M.1 := by
  let : Module.Finite R (H1 B.X.hom V) := (deRhamH1_finite_free_and_rank B V).1
  let : Module.Free R (H1 B.X.hom V) := (deRhamH1_finite_free_and_rank B V).2.1
  obtain ⟨N, hN⟩ := M.2.1
  obtain ⟨hF, hFree⟩ := finite_free_of_isCompl hN
  obtain ⟨hNF, hNFree⟩ := finite_free_of_isCompl hN.symm
  let := hNF
  let := hNFree
  let F := M.1.quotientEquivOfIsCompl N hN
  obtain ⟨X, e, W, hW, β, hβ, _, _, _, hM⟩ := artinianHodgeSummandRealization R I hI hm B V M.1
    hF hFree (Module.Finite.equiv F.symm) (Module.Free.of_equiv F.symm) M.2.2
  let := hW
  refine ⟨X, e, W, hW, ?_⟩
  let C : CompatibleDeRhamCharts e.hom W V := ⟨β, hβ⟩
  change (hodgeF1 X.X.hom W).comap (deRhamRationalPullback hI W V (homToHom0 e.hom)) = M.1
  rw [deRhamRationalPullback_ofHom, deRhamPullbackH1_eq_of_compatible hI W V e.hom C]
  exact hM

omit [IsLocalRing (R ⧸ I)] in
/-- Two reduced markings yield the same transported Hodge step exactly when
the rational isomorphism from one marking to the other lifts. -/
theorem markedHodgeF1_eq_iff (e : Rationalization.of A₀ ≅ Rationalization.of C₀)
    (f : Rationalization.of B₀ ≅ Rationalization.of C₀) :
    markedHodgeF1 hI U W e = markedHodgeF1 hI V W f ↔
      ∃ g : Rationalization.of A ≅ Rationalization.of B, rationalBaseChangeIso (quotientBaseMap I) g = e ≪≫ f.symm := by
  rw [exists_rationalIso_iff_markedHodgeF1 hI U V (e ≪≫ f.symm)]
  let F := deRhamRationalPullbackEquiv hI V W f
  have hcomp : (deRhamRationalPullback hI U V (e ≪≫ f.symm).hom).comp F.toLinearMap =
      deRhamRationalPullback hI U W e.hom := by
    rw [show F.toLinearMap = deRhamRationalPullback hI V W f.hom from rfl,
      ← deRhamRationalPullback_comp]
    change deRhamRationalPullback hI U W ((e.hom ≫ f.inv) ≫ f.hom) = _
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  rw [← (Submodule.comap_injective_of_surjective F.surjective).eq_iff]
  change markedHodgeF1 hI U W e = markedHodgeF1 hI V W f ↔
    (markedHodgeF1 hI U V (e ≪≫ f.symm)).comap F.toLinearMap = markedHodgeF1 hI V W f
  unfold markedHodgeF1
  rw [← Submodule.comap_comp, hcomp]

end Langlands.AbelianScheme
