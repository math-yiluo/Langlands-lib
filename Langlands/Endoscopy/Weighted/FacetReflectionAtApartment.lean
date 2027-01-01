import Langlands.Endoscopy.Weighted.FacetBuildingReflection
import Langlands.Endoscopy.Weighted.FacetSpecialNormalizer
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Geometry.Building.BoundedOpenStabilizerAssembly
import Langlands.GroupScheme.Adjoint.CenterQuotientEnvelope
import Langlands.GroupScheme.Rational.CocharacterCentralizerPointDetection
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Rational.CrossTorusRootTransport

/-! # Root fixers at a chart point in the prescribed split apartment -/

noncomputable section
universe i x y r u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.Geometry.Building Langlands.CharZeroLocalField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.Chart
open Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} (C : Chart R P) {v : ToralPoint D ℚ}
    [IsAffineHom C.G.X.hom] (M : ParahoricBuildingData C.G)

private local instance chartPointTopology : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

local notation "Ad" => (fun g : rationalPoints C.G =>
  adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g))
local notation "Y" => fun x : M.Apartment => M.compactStabilizer (M.apartmentMap x)

omit [IsAffineHom C.G.X.hom] in
private theorem conjugate_point (h g : rationalPoints C.G) :
    g ≫ (C.G.innerIso h).hom.hom.hom = MulAut.conj h g := by
  rw [GroupScheme.comp_innerIso_hom, constantPoint_self, MulAut.conj_apply]

private theorem unipotent_conj_symm (h g : rationalPoints C.G) (hg : IsNilpotent (Ad g - 1)) :
    IsNilpotent (Ad ((MulAut.conj h).symm g) - 1) := by
  let a : (Module.End F (Additive (lieKernel C.G F)))ˣ :=
    ⟨Ad h⁻¹, Ad h, by simp only [← map_mul, inv_mul_cancel, map_one],
      by simp only [← map_mul, mul_inv_cancel, map_one]⟩
  simp only [MulAut.conj_symm_apply, map_mul]
  exact CenterQuotient.isNilpotent_units_conj_sub_one a hg

private theorem fixes_conjugate (x : M.Apartment) (h : rationalPoints C.G)
    (hfix : ∀ g, C.Fixes v g ↔ g ∈ M.compactStabilizer (h • M.apartmentMap x))
    (g : rationalPoints C.G) : C.Fixes v (MulAut.conj h g) ↔ g ∈ Y x := by
  rw [hfix]
  change MulAut.conj h g ∈ (M.compactStabilizer (h • M.apartmentMap x) : Set _) ↔ _
  rw [M.coe_compactStabilizer_smul]
  exact (MulAut.conj h).injective.mem_set_image

private theorem compact_at (x : M.Apartment) (h : rationalPoints C.G)
    (hfix : ∀ g, C.Fixes v g ↔ g ∈ M.compactStabilizer (h • M.apartmentMap x))
    (hk : IsCompact (C.fixer v : Set (rationalPoints C.G))) :
    IsCompact (Y x : Set (rationalPoints C.G)) := by
  let : Smooth C.G.X.hom := C.redG.smooth
  let : IsAffine C.G.X.left := isAffine_of_isAffineHom C.G.X.hom
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  have he : (Y x : Set (rationalPoints C.G)) = (MulAut.conj h).symm '' (C.fixer v : Set _) := by
    ext g
    constructor
    · intro hg
      exact ⟨_, (C.fixes_conjugate M x h hfix g).mpr hg, (MulAut.conj h).symm_apply_apply g⟩
    · rintro ⟨k, hk, rfl⟩
      apply (C.fixes_conjugate M x h hfix _).mp
      rwa [MulEquiv.apply_symm_apply]
  rw [he]
  apply hk.image
  exact (continuous_const.mul continuous_id).mul continuous_const

private theorem closure_of_transport {H : Type*} [Group H] {s t : Set H}
    (e : H ≃* H) (g : H) (hg : e g ∈ Subgroup.closure s)
    (h : ∀ k ∈ s, e.symm k ∈ t) : g ∈ Subgroup.closure t := by
  have hle : Subgroup.closure s ≤ (Subgroup.closure t).comap e.symm.toMonoidHom :=
    (Subgroup.closure_le _).mpr fun k hk => Subgroup.subset_closure (h k hk)
  have hh : e.symm (e g) ∈ Subgroup.closure t := hle hg
  rwa [MulEquiv.symm_apply_apply] at hh

private theorem closure_of_conjugate_mem (x : M.Apartment) (h : rationalPoints C.G)
    (hfix : ∀ g, C.Fixes v g ↔ g ∈ M.compactStabilizer (h • M.apartmentMap x))
    (g : rationalPoints C.G) (hg : MulAut.conj h g ∈ C.reflectionGroup v) :
    g ∈ Subgroup.closure {g : rationalPoints C.G | g ∈ Y x ∧ IsNilpotent (Ad g - 1)} := by
  unfold reflectionGroup at hg
  refine closure_of_transport (MulAut.conj h) g hg ?_
  intro k hk
  refine ⟨(C.fixes_conjugate M x h hfix _).mp ?_, C.unipotent_conj_symm h k hk.2⟩
  rw [MulEquiv.apply_symm_apply]
  exact hk.1

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} [Mono a.hom.hom.left]

omit [IsAffineHom T.toGrp.X.hom] [Mono a.hom.hom.left] in
/-- Root groups in the building apartment give chart root fixers after conjugation
whenever their characters vanish on the transported cocharacters orthogonal to `α`. -/
private theorem filtration_le_rootFixers (hM : M.SatisfiesApartmentAxioms)
    (ha : IsMaximalSplitTorus a) (x : M.Apartment) (h : rationalPoints C.G)
    (hfix : ∀ g, C.Fixes v g ↔ g ∈ M.compactStabilizer (h • M.apartmentMap x))
    (e : M.S ≅ T) (he : M.i ≫ (C.G.innerIso h).hom = CommGroupScheme.groupHom e.hom ≫ a)
    (α : relativeRoots a) (b : characterLattice M.S) (hb : b ∈ relativeRoots M.i)
    (hL : ∀ ν : cocharacterLattice M.S, latticePairing T α.val (cocharacterLattice.congr e ν) = 0 →
      latticePairing M.S b ν = 0) :
    M.filtration x b 0 ≤ (Subgroup.closure (C.rootFixers v a α.val)).comap
      (MulAut.conj h).toMonoidHom := by
  let : Smooth C.G.X.hom := C.redG.smooth
  intro g hg
  have hg' : MulAut.conj h g ∈ (RelativeRoot.subgroup a (characterLattice.congr e b)).carrier
      (Over.mk (𝟙 _)) := by
    rw [← C.conjugate_point]
    exact RelativeRoot.comp_mem_subgroup_of_transport e (C.G.innerIso h).hom he b
      (M.apartment.filtration_le_rootGroupPoints x b 0 hg)
  have hne : characterLattice.congr e b ≠ 0 :=
    (map_ne_zero_iff _ (characterLattice.congr e).injective).mpr hb.1
  change MulAut.conj h g ∈ Subgroup.closure _
  refine Subgroup.subset_closure ⟨(C.fixes_conjugate M x h hfix g).mpr ?_,
    Dynamic.isNilpotent_adjoint_sub_one_of_mem_rootSubgroup a ha.1.1 hne hg', ?_⟩
  · apply M.sharpFixer_le_compactStabilizer hM.topologyCompatible (Set.mem_singleton x)
    apply M.apartment.rootFixer_le_sharpFixer ⟨b, hb⟩ {x}
    rw [KPApartmentData.rootFixer_singleton]
    exact hg
  · intro ν hν
    obtain ⟨ν₀, rfl⟩ := (cocharacterLattice.congr e).surjective ν
    exact RelativeRoot.subgroup_le_dynamicCentralizer_of_pairing_eq_zero a _ _
      ((latticePairing_congr e b ν₀).trans (hL ν₀ hν)) _ hg'

/-- Replace the initial representative by one generated by the relevant root fixers,
keeping exactly its action on the full character lattice. -/
private theorem exists_rootFixers_representative (hM : M.SatisfiesApartmentAxioms)
    (hp : Odd (residueChar F))
    (hker : ∀ g : rationalPoints C.G, Ad g = 1 → ∀ y : M.ReducedBuilding, g • y = y)
    (hv : C.Special v) (hk : IsCompact (C.fixer v : Set (rationalPoints C.G)))
    (ha : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (x : M.Apartment) (h : rationalPoints C.G)
    (hfix : ∀ g, C.Fixes v g ↔ g ∈ M.compactStabilizer (h • M.apartmentMap x))
    (e : M.S ≅ T) (he : M.i ≫ (C.G.innerIso h).hom = CommGroupScheme.groupHom e.hom ≫ a)
    (Dr : RelativeRootReflectionData a) (α : relativeRoots a) :
    ∃ m : normalizerPoints a, m.val ∈ Subgroup.closure (C.rootFixers v a α.val) ∧
      weylAction a m = weylAction a (Dr.representative α) := by
  let E := normalizerPointsTransportEquiv e (C.G.innerIso h) he
  have hE (n : normalizerPoints M.i) : (E n).val = MulAut.conj h n.val := C.conjugate_point h n.val
  obtain ⟨n', hn', he'⟩ := exists_mem_reflectionGroup_of_special hv ha hsub (Dr.representative α)
  obtain ⟨n, rfl⟩ := E.surjective n'
  have hx : n • x = x := by
    have hnf := C.fixes_of_mem_reflectionGroup hn'
    rw [hE, C.fixes_conjugate M x h hfix] at hnf
    apply M.apartment.apartmentMap_injective M.isConnectedReductive M.isMaximalSplitTorus
    change M.apartmentMap (n • x) = M.apartmentMap x
    rw [← M.normalizer_smul_apartmentMap]
    exact (M.mem_compactStabilizer.mp hnf).2
  have hn := C.closure_of_conjugate_mem M x h hfix n.val ((hE n) ▸ hn' :
    MulAut.conj h n.val ∈ C.reflectionGroup v)
  have hw (χ : characterLattice M.S) :
      characterLattice.congr e (weylAction M.i n χ) =
        weylAction a (Dr.representative α) (characterLattice.congr e χ) := by
    rw [← he']
    exact (weylAction_transport e (C.G.innerIso h) he n χ).symm
  have hsq : weylAction M.i n ^ 2 = 1 := by
    apply LinearEquiv.ext
    intro χ
    apply (characterLattice.congr e).injective
    rw [sq, LinearEquiv.mul_apply, hw, hw, ← LinearEquiv.mul_apply, ← sq,
      reflection_action_sq Dr α]
    rfl
  let L := {ν : cocharacterLattice M.S | latticePairing T α.val (cocharacterLattice.congr e ν) = 0}
  have hL : ∀ ν ∈ L, ∀ χ, latticePairing M.S (weylAction M.i n χ) ν = latticePairing M.S χ ν := by
    intro ν hν χ
    change latticePairing T α.val (cocharacterLattice.congr e ν) = 0 at hν
    rw [← latticePairing_congr e (weylAction M.i n χ) ν, hw, Dr.action, map_sub,
      LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, hν, smul_zero, sub_zero,
      latticePairing_congr]
  obtain ⟨m, hm, hwm⟩ := M.exists_weylAction_eq_of_unipotent_fixers hM hp hker (Y x)
    (C.compact_at M x h hfix hk) x n hx hn hsq L hL _
    (C.filtration_le_rootFixers M hM ha x h hfix e he α)
  refine ⟨E m, ?_, ?_⟩
  · rw [hE]
    exact hm
  · apply LinearEquiv.ext
    intro χ
    obtain ⟨ξ, rfl⟩ := (characterLattice.congr e).surjective χ
    exact (weylAction_transport e (C.G.innerIso h) he m ξ).trans (by rw [hwm, hw])

/-- At an odd residue prime, the chart reflection claim follows from specialness and the
identification of the chart fixer with the bounded stabilizer in the prescribed apartment,
provided the adjoint kernel acts trivially. -/
theorem rootReflections_of_apartment (hM : M.SatisfiesApartmentAxioms)
    (hp : Odd (residueChar F))
    (hker : ∀ g : rationalPoints C.G, Ad g = 1 → ∀ y : M.ReducedBuilding, g • y = y)
    (hv : C.Special v) (hk : IsCompact (C.fixer v : Set (rationalPoints C.G)))
    (ha : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (x : M.Apartment) (h : rationalPoints C.G)
    (hfix : ∀ g, C.Fixes v g ↔ g ∈ M.compactStabilizer (h • M.apartmentMap x))
    (e : M.S ≅ T) (he : M.i ≫ (C.G.innerIso h).hom = CommGroupScheme.groupHom e.hom ≫ a) :
    C.RootReflections v a := by
  obtain ⟨Dr, -⟩ := relativeRootReflectionExistence F C.G C.redG T a ha
  choose m hm hw using C.exists_rootFixers_representative M hM hp hker hv hk ha hsub x h hfix e he Dr
  refine ⟨{ Dr with representative := m, action := ?_ }, hm⟩
  intro α χ
  rw [hw, Dr.action]

end Langlands.Endoscopy.Weighted.Facet.Chart
