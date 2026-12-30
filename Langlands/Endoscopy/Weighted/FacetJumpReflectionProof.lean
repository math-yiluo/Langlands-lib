import Langlands.Endoscopy.Weighted.FacetJumpApartment
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetKPLatticePoint
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof
import Langlands.Geometry.Building.ActualAffineRootLocalFiniteness
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison

/-! # The chart reflection at an exact depth-zero jump -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {P : ParahoricBuildingData G}

/-- Apply Iwasawa decomposition with respect to a chamber incident to a
representative of the given point. The chamber parahoric fixes that point. -/
theorem exists_unipotent_apartmentMap (hP : P.SatisfiesApartmentAxioms)
    (y : P.ReducedBuilding) (ν : cocharacterLattice P.S) (hν : IsGenericCocharacter P.i ν) :
    ∃ u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ P.i)).carrier (Over.mk (𝟙 _)),
      ∃ x : P.Apartment, u • P.apartmentMap x = y := by
  obtain ⟨g, z, hz⟩ := P.apartment.exists_smul_apartmentMap y
  obtain ⟨c, hc, hzc⟩ :=
    (P.toValuationBuildingData.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
      P.hasOppositeFactorPairs).exists_regularPoint_closure z
  have hC : AffineRootSystem.IsChamber P.affineRoots
      (AffineRootSystem.facet P.affineRoots c) := ⟨c, hc, rfl⟩
  obtain ⟨u, hu, n, p, hp, hg⟩ :=
    iwasawaDecomposition F G P Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
      inferInstance hP _ ν hC hν g
  have hpz : p ∈ P.parahoricAt z := by
    have h₁ : P.parahoric (AffineRootSystem.facet P.affineRoots c) ≤ P.parahoric {c} :=
      P.parahoric_anti (Set.singleton_subset_iff.2 (AffineRootSystem.mem_facet_self _ c))
    have h₂ : P.parahoric {c} ≤ P.parahoric {z} :=
      sup_le_sup_left
        (P.apartment.sharpFixer_singleton_le_of_mem_facetClosure hP.mem_or_two_smul_mem hzc) _
    exact h₂ (h₁ hp)
  have hfix : p • P.apartmentMap z = P.apartmentMap z :=
    (P.toValuationBuildingData.mem_compactStabilizer.1
      (P.parahoricAt_le_compactStabilizer hP.topologyCompatible z hpz)).2
  refine ⟨u, standardUnipotent_le_dynamicUnipotent P.i ν (isStandardCocharacter_empty_self P.i ν)
    _ hu, n • z, ?_⟩
  rw [← hz, hg, mul_smul, hfix, mul_smul]
  exact congrArg (fun b : P.ReducedBuilding => u • b) (P.apartment.apartmentMap_smul n z)

end General

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {Bd : KPBuildingDatum C.G} {v : ToralPoint D ℚ}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} {hP : Bd.base.SatisfiesApartmentAxioms}

local notation "K" => SeparableClosure F

/-- A comparison point can be written using a conjugation that carries the
reference torus to any specified maximal split torus of the chart apartment. -/
theorem KPPoint.exists_in_apartment (Q : C.KPPoint Bd hP v)
    (hL : (kpLieFiltration Bd hP).IsAdjointCompatible) (h2 : IsUnit (2 : 𝒪[F]))
    (hsep : ∀ y y' : Bd.base.ReducedBuilding,
      (∀ d : ℚ, (kpLieFiltration Bd hP).lieFiltrationOnBuilding hL y d =
        (kpLieFiltration Bd hP).lieFiltrationOnBuilding hL y' d) → y = y')
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) :
    ∃ (g : rationalPoints C.G) (e : Bd.base.S ≅ T) (x : Bd.base.Apartment),
      Bd.base.i ≫ (C.G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ a ∧
      C.KPLatticeAt Bd hP v x g ∧ C.KPFixerAt Bd v x g := by
  have : Smooth C.G.X.hom := C.redG.smooth
  have : ConnectedSpace C.G.X.left := C.redG.connectedSpace
  obtain ⟨g, f, hf⟩ := smoothMaximalSplitTorusConjugacy F C.G Bd.base.S T Bd.base.i a
    Bd.base.isMaximalSplitTorus ha
  let e : Bd.base.S ≅ T :=
    { hom := Additive.ofMul f.hom
      inv := Additive.ofMul f.inv
      hom_inv_id := congrArg Additive.ofMul f.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul f.inv_hom_id }
  have he : Bd.base.i ≫ (C.G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ a := hf
  have hS : IsSplitTorus Bd.base.S.toGrp := Bd.base.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨ν, hν⟩ := hS.exists_genericCocharacter Bd.base.i
  let y := Q.g • Bd.base.apartmentMap Q.x
  obtain ⟨u, hu, x, hx⟩ := exists_unipotent_apartmentMap hP (g⁻¹ • y) ν hν
  have hy : (g * u) • Bd.base.apartmentMap x = y := by rw [mul_smul, hx, smul_inv_smul]
  let L := kpLieFiltration Bd hP
  have hlat (d : ℚ) (X : RationalLie.Space C.G) :
      C.splitBound v d (GeometricLie.extend K C.G X).val ↔
      (GenericLie.equiv 𝒪[F] C.G).symm X ∈ L.lieFiltrationOnBuilding hL y d := by
    unfold y
    rw [Q.lattice d X, lieFiltrationOnBuilding_smul_apartmentMap, mem_map_genericAdjoint]
  have hlu : C.KPLatticeAt Bd hP v x (g * u) := by
    intro d X
    rw [hlat d X, ← hy, lieFiltrationOnBuilding_smul_apartmentMap, mem_map_genericAdjoint]
  have hl := hlu.remove_dynamic_unipotent hL h2 ha hs e he hu
  refine ⟨g, e, x, he, hl, ?_⟩
  have heq : g • Bd.base.apartmentMap x = y := by
    apply hsep
    intro d
    ext Z
    rw [lieFiltrationOnBuilding_smul_apartmentMap, mem_map_genericAdjoint]
    have hZ := (hl d (GenericLie.equiv 𝒪[F] C.G Z)).symm.trans
      (hlat d (GenericLie.equiv 𝒪[F] C.G Z))
    rwa [LinearEquiv.symm_apply_apply] at hZ
  intro b
  rw [heq]
  exact Q.fixer b

/-- Residue characteristic two under the good-prime bound forces the entire
chart to have rank zero, so no vector can have exact depth zero in that case. -/
theorem isUnit_two_of_jump {N : ℕ} (hgood : WaldspurgerGood N (ringChar k))
    (hrank : Module.finrank ℤ D.X ≤ N) {Y : Additive (lieKernel C.G K)}
    (h : ¬ C.splitBound v 1 Y) : IsUnit (2 : 𝒪[F]) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro hz
  have hcast : ((2 : ℕ) : k) = 0 := by
    simpa only [map_ofNat, map_zero, Nat.cast_ofNat] using congrArg A.residue hz
  have hd := (CharP.cast_eq_zero_iff k (ringChar k) 2).mp hcast
  have hp := (Nat.prime_dvd_prime_iff_eq hgood.1 Nat.prime_two).mp hd
  have hdim : Module.finrank ℤ D.X = 0 := by have := hgood.2.1; omega
  have : Subsingleton D.X := Module.finrank_zero_iff.mp hdim
  apply h
  constructor
  · intro χ
    rw [Subsingleton.elim χ 0, map_zero]
    simp
  · intro b
    exact False.elim (D.datum.ne_zero b (Subsingleton.elim _ _))

/-- A relative weight vector of exact depth zero supplies a full-kernel
reflection in the subgroup generated by adjoint-unipotent fixers. -/
theorem exists_reflection_of_jump : JumpReflectionStatement.{i,x,y,r,u} := by
  intro hlat D I R k _ _ F _ _ _ _ A B P C W t v N hgood hrank hnorm hreal hpos
    T _ a ha hs _ α hα X hX h0 hplus
  obtain ⟨𝔅, hV, hUR⟩ := bruhatTitsCompletionCertificate.{u}
  have hP := (hV F C.G C.redG).affineRootSystem.apartmentAxioms
  obtain ⟨Q⟩ := facetKPPoint_of_pieces hlat kpAdjointCompatible kpLatticePoint
    FixesRational.fixesRational
    𝔅 hV hUR hgood hrank hnorm hreal hpos hP
  have hL := kpAdjointCompatible 𝔅 hV hUR F C.G C.redG hP
  have h2 := isUnit_two_of_jump hgood hrank (hplus 1 one_pos)
  obtain ⟨g, e, x, he, hl, hf⟩ := Q.exists_in_apartment hL h2
    (kpLatticePoint 𝔅 hV hUR F C.G C.redG hP hL) ha hs
  exact exists_reflection_of_jump_in_apartment hP hl hf ha e he hα X hX h0 hplus

end Langlands.Endoscopy.Weighted.Facet.Chart
