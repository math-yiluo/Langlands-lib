import Langlands.Endoscopy.Weighted.LocalFaceTorus
import Langlands.GroupScheme.IntegralModel.GenericPointGroup
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionReduction
import Langlands.GroupScheme.Rational.FixedSubtorusReflections

/-! # Face embeddings from closed immersions of integral models -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {M : IntegralModel R K H} {N : IntegralModel R K G} {j : H ⟶ G}

/-- A closed immersion of integral models cuts out the Lie lattice by inverse image. -/
theorem Hom.mem_lieLattice_iff (φ : M.Hom N j) (hc : IsClosedSubgroup φ.hom)
    (x : GenericLie R H) : x ∈ M.lieLattice ↔ GenericLie.map R j x ∈ N.lieLattice := by
  refine ⟨fun h => φ.map_lieLattice_le ⟨x, h, rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (N.mem_lieLattice_iff_exists_lieKernelMap _).mp h
  let z := (M.genericLieEquiv.symm x).toMul
  let θ := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) (Algebra.ofId R K)
  have he : z.val ≫ φ.hom.hom.hom = Lie.affineMap N.group θ y.val := by
    refine Eq.trans ?_ (congrArg Subtype.val hy).symm
    unfold z
    rw [M.genericLieEquiv_symm_val, N.genericLieEquiv_symm_val,
      ← Lie.affineBaseChangeEquiv_target]
    have hi : M.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map φ.hom =
        j ≫ N.genericIso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, φ.generic_comm]
    apply congrArg (Lie.affineBaseChangeEquiv R K N.group (DualNumber K))
    change (_ ≫ _) ≫ _ = ((GenericLie.equiv R H x).toMul.val ≫ j.hom.hom) ≫ _
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hi]
  obtain ⟨t, ht⟩ := Lie.exists_comp_eq_of_affineMap φ.hom hc θ
    (coefficientAlgMap_ofId_injective (R := R) (K := K)) y.val z.val he
  let : Mono φ.hom.hom.hom := hc.mono_overHom
  have ht' : t ∈ lieKernel M.group (CommRingCat.of R) :=
    mem_lieKernel_of_comp φ.hom t (by rw [ht]; exact y.property)
  refine (M.mem_lieLattice_iff_exists_lieKernelMap _).mpr ⟨⟨t, ht'⟩, Subtype.ext ?_⟩
  apply (cancel_mono φ.hom.hom.hom).mp
  change Lie.affineMap M.group θ t ≫ φ.hom.hom.hom = z.val ≫ φ.hom.hom.hom
  rw [← Lie.affineMap_comp_grpHom, ht, he]

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Endoscopy.Weighted.LocalLevi
open GroupScheme Nonstandard
open scoped ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    (C : LocalLevi π ρ S) (C' : LocalLevi π ρ' S') (ν : cocharacterLattice C.P.torus)
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- A closed immersion of the ambient integral models onto a face on
the generic fibre, compatible with the common torus coordinates. -/
structure FaceModel (d : D'.X ≃ₗ[ℤ] D.X) where
  j : C'.G ⟶ C.G
  rep : (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy j
  model : C'.B.Hom C.B j
  closed : IsClosedSubgroup model.hom
  iso : C.P.torus ≅ C'.P.torus
  comp : CommGroupScheme.groupHom iso.hom ≫ C'.P.inclusion ≫ C'.i ≫ j = C.P.inclusion ≫ C.i
  weight : ∀ χ, (CB).map iso.hom ≫ C'.L.weight χ = C.L.weight (d χ)

namespace FaceModel
variable {C C' ν} {d : D'.X ≃ₗ[ℤ] D.X} (P : C.FaceModel C' ν d)

theorem push (τ : cocharacterLattice C.P.torus) :
    C'.torusMap (τ ≫ P.iso.hom) ≫ P.j = C.torusMap τ := by
  unfold torusMap
  change ((CommGroupScheme.groupHom τ ≫ CommGroupScheme.groupHom P.iso.hom) ≫ _) ≫ _ = _
  simp only [Category.assoc, P.comp]

theorem direction_push (τ : cocharacterLattice C.P.torus) (χ : D'.X) :
    (C'.direction (τ ≫ P.iso.hom)).z χ = (C.direction τ).z (d χ) := by
  rw [direction_apply, direction_apply, cocharacterLattice.baseChange_comp,
    ← FixedSubtorusReflection.latticePairing_comp, P.weight]

variable (h : C.Integral) (hs : S ⊆ (C.direction ν).zeros)
  (hr : ∀ j, ∃ i, d (D'.datum.root j) = D.datum.root i ∧ (j ∈ S' ↔ i ∈ S))

include h hs hr in
/-- Pushing a regular base direction identifies the two base Levi subgroups
as the same centralizer inside the larger group. -/
theorem base_rep : (Dynamic.centralizer (C.torusMap (C.chartVector 0))).IsRepresentedBy
    (C'.i ≫ P.j) := by
  let τ := C.chartVector 0
  have hz : (C'.direction (τ ≫ P.iso.hom)).zeros = S' := by
    ext j
    obtain ⟨i, hi, hj⟩ := hr j
    refine Iff.trans ?_ ((Set.ext_iff.mp (C.chart_zeros 0) i).trans hj.symm)
    change (C'.direction (τ ≫ P.iso.hom)).z _ = 0 ↔ (C.direction τ).z _ = 0
    rw [P.direction_push, hi]
  have hp := (C'.centralizer_iff _).mpr hz
  have hj : IsClosedSubgroup P.j := by
    have hm := C.B.isRepresentedBy_cellLeviHom (C.modelVector h ν)
    rw [C.generic_modelVector] at hm
    rw [← P.rep.isoOfIsRepresentedBy_hom_comp hm]
    exact IsClosedSubgroup.iso_comp (P.rep.isoOfIsRepresentedBy hm) (C.B.cellLeviHom_closed _)
  have hi := hp.2
  rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ _ hj, P.push] at hi
  have hl : Dynamic.centralizer (C.torusMap τ) ≤ SubgroupFunctor.range P.j := by
    rw [P.rep.2]
    exact C.centralizer_le _ _ ((C.chart_zeros 0).le.trans hs)
  refine ⟨?_, (RepresentedParabolicLeviIntersection.range_comp_eq_inf_of_range_eq_comap _ _ hi).trans
    (SubgroupFunctor.ext fun X => inf_eq_right.mpr (hl X))⟩
  let : Mono C'.i.hom.hom := hp.1
  let : Mono P.j.hom.hom := P.rep.1
  rw [Grp.comp_hom_hom]
  infer_instance

def embedding : C.FaceEmbedding C' ν where
  j := P.j
  rep := P.rep
  unit k := by rw [P.model.integralPoints_eq_comap P.closed]; rfl
  lattice x := P.model.mem_lieLattice_iff P.closed ((GenericLie.equiv ↥𝒪[F] C'.G).symm x)
  levi := ((C.centralizer_iff _).mpr (C.chart_zeros 0)).isoOfIsRepresentedBy (P.base_rep h hs hr)
  comp := ((C.centralizer_iff _).mpr (C.chart_zeros 0)).isoOfIsRepresentedBy_hom_comp (P.base_rep h hs hr)

def torus : (P.embedding h hs hr).Torus d where
  iso := P.iso
  weight := P.weight
  comp := by
    apply (P.base_rep h hs hr).hom_ext
    rw [Category.assoc, Category.assoc, P.comp]
    exact congrArg (C.P.inclusion ≫ ·) (P.embedding h hs hr).comp.symm

end FaceModel
end Langlands.Endoscopy.Weighted.LocalLevi
