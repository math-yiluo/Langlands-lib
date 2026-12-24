import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction
import Langlands.Endoscopy.Weighted.FacetRadical
import Langlands.Geometry.Building.RealTorusAction
import Langlands.GroupScheme.Rational.Statement
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.Geometry.Building.ReflectionRealizationUniqueness
import Langlands.LinearAlgebra.RationalRealSpan

/-! # The maximal split torus of an inherited chart and the fixed apartment -/

noncomputable section

open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj TensorProduct

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Inherited

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t : Transport R k} {e : V ≃ₗ[ℝ] RealCocharacters D}
  {v₀ : ToralPoint D ℚ} {W : Words I}

/-- **The fixed apartment as the cocharacter space of a maximal split torus.** A maximal
split torus `incl : torus ⟶ Y.C.G` of the chart group, a restriction `restrict` of the
characters of the chart torus to it, and a real isomorphism `emb` from its real cocharacter
space onto the fixed apartment `t.flat e ∅` such that:

- `pairing`: the value at `emb v` of a character `χ` is the pairing of `restrict χ` with `v`;
- `roots`: the relative roots of `incl` are exactly the nonzero restrictions of the roots `R`;
- `isometry`: the rational points of the normalizer act isometrically through `emb`;
- `apartment`: every cocharacter `ν` of the torus lies in the apartment of the chart, with
  weights `χ ↦ ⟨restrict χ, ν⟩` on the characters of the chart torus. -/
structure SplitApartment (Y : Inherited t S W v₀ e P) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  incl : torus.toGrp ⟶ Y.C.G
  maximal : IsMaximalSplitTorus incl
  restrict : D.X →ₗ[ℤ] characterLattice torus
  emb : RealTorusSpace.V torus ≃ₗ[ℝ] t.flat e ∅
  pairing (χ : D.X) (v : RealTorusSpace.V torus) :
    e (emb v : V) (ratMap D.X χ) = RealTorusSpace.eval torus (restrict χ) v
  roots (ψ : characterLattice torus) :
    ψ ∈ relativeRoots incl ↔ ψ ≠ 0 ∧ ∃ a ∈ R, restrict (D.datum.root a) = ψ
  isometry (n : normalizerPoints incl) (v : RealTorusSpace.V torus) :
    haveI := maximal.isSplitSubtorus.mono
    ‖emb (RealTorusSpace.normalizerAction incl n v)‖ = ‖emb v‖
  apartment (ν : cocharacterLattice torus) :
    Y.C.InApartment (CommGroupScheme.groupHom ν ≫ incl)
      (((latticePairing torus).flip ν).comp restrict)

namespace SplitApartment

open Langlands.LinearAlgebra.RationalSpan

variable {Y : Inherited t S W v₀ e P} (Z : Y.SplitApartment)

/-- The vector of the fixed apartment dual to a rational character of the torus. -/
def charVector : (ℚ ⊗[ℤ] characterLattice Z.torus) →+ t.flat e ∅ where
  toFun x := (InnerProductSpace.toDual ℝ (t.flat e ∅)).symm
    (((RealTorusSpace.pair Z.torus (toReal _ x)).comp
      Z.emb.symm.toLinearMap).toContinuousLinearMap)
  map_zero' := by simp
  map_add' x y := by simp [LinearMap.add_comp]

theorem inner_charVector (x : ℚ ⊗[ℤ] characterLattice Z.torus) (z : t.flat e ∅) :
    ⟪Z.charVector x, z⟫ = RealTorusSpace.pair Z.torus (toReal _ x) (Z.emb.symm z) :=
  InnerProductSpace.toDual_symm_apply

theorem inner_charVector_toRat (ψ : characterLattice Z.torus) (z : t.flat e ∅) :
    ⟪Z.charVector (toRat ψ), z⟫ = RealTorusSpace.eval Z.torus ψ (Z.emb.symm z) := by
  rw [inner_charVector, toReal_toRat, RealTorusSpace.eval_eq_pair]

/-- The dual vector of the restriction of an absolute root is its root vector. -/
theorem rootVector_eq (a : D.I) :
    t.rootVector e a = Z.charVector (toRat (Z.restrict (D.datum.root a))) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [Transport.inner_rootVector, inner_charVector_toRat, ← Z.pairing,
    LinearEquiv.apply_symm_apply]

theorem charVector_toRat_eq_zero_iff (ψ : characterLattice Z.torus) :
    Z.charVector (toRat ψ) = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    refine Geometry.Building.eq_zero_of_eval_eq_zero Z.maximal.isSplitSubtorus.1 fun v => ?_
    have := Z.inner_charVector_toRat ψ (Z.emb v)
    rwa [h, inner_zero_left, LinearEquiv.symm_apply_apply, eq_comm] at this
  · rintro rfl
    rw [map_zero, map_zero]

/-- The root vectors of `R` are the dual vectors of the relative roots. -/
theorem mem_rootVectors_iff {z : t.flat e ∅} :
    z ∈ t.rootVectors e R ↔ ∃ ψ ∈ relativeRoots Z.incl, Z.charVector (toRat ψ) = z := by
  rw [Transport.mem_rootVectors]
  constructor
  · rintro ⟨hz, a, ha, rfl⟩
    refine ⟨Z.restrict (D.datum.root a), (Z.roots _).2 ⟨fun h0 => hz ?_, a, ha, rfl⟩,
      (Z.rootVector_eq a).symm⟩
    rw [Z.rootVector_eq, h0, map_zero, map_zero]
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨hψ0, a, ha, rfl⟩ := (Z.roots ψ).1 hψ
    exact ⟨fun h => hψ0 ((Z.charVector_toRat_eq_zero_iff _).1 h), a, ha, Z.rootVector_eq a⟩

/-- A rational point of the normalizer preserves inner products of dual vectors of
characters, acting on them through its Weyl action. -/
theorem inner_charVector_weylAction (n : normalizerPoints Z.incl)
    (ψ φ : characterLattice Z.torus) :
    haveI := Z.maximal.isSplitSubtorus.mono
    ⟪Z.charVector (toRat (weylAction Z.incl n ψ)), Z.charVector (toRat (weylAction Z.incl n φ))⟫ =
      ⟪Z.charVector (toRat ψ), Z.charVector (toRat φ)⟫ := by
  have := Z.maximal.isSplitSubtorus.mono
  let N : t.flat e ∅ ≃ₗ[ℝ] t.flat e ∅ :=
    Z.emb.symm ≪≫ₗ RealTorusSpace.normalizerAction Z.incl n ≪≫ₗ Z.emb
  have hN : ∀ z, ‖N z‖ = ‖z‖ := fun z => by
    simpa [N] using Z.isometry n (Z.emb.symm z)
  let N' : t.flat e ∅ ≃ₗᵢ[ℝ] t.flat e ∅ := { N with norm_map' := hN }
  have key : ∀ χ, N (Z.charVector (toRat χ)) = Z.charVector (toRat (weylAction Z.incl n χ)) := by
    intro χ
    refine ext_inner_right ℝ fun z => ?_
    obtain ⟨w, rfl⟩ := N.surjective z
    have h1 := N'.inner_map_map (Z.charVector (toRat χ)) w
    change ⟪N _, N w⟫ = _ at h1
    rw [h1, inner_charVector_toRat, inner_charVector_toRat]
    simp only [N, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact (RealTorusSpace.eval_aut (normalizingAut Z.incl n) χ _).symm
  rw [← key, ← key]
  exact N'.inner_map_map _ _

end SplitApartment

end Inherited

/-- **The fixed apartment of an inherited chart** (Borel–Tits, §§4–5; Borel, *Linear algebraic
groups*, §§20–21): for inherited data `Y` with an invariant metric, the special base point gives
a maximal split torus of the chart group whose real cocharacter space is the fixed apartment
`t.flat e ∅`, with the restriction of characters, the relative roots, the isometric action of
the normalizer and the apartment cocharacters as in `Inherited.SplitApartment`. -/
def SplitApartmentStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ},
    t.Invariant e → ∀ Y : Inherited t S W v₀ e P, Nonempty Y.SplitApartment

open Langlands.LinearAlgebra.RationalSpan in
/-- **The root vectors form a root set**, given the fixed apartment as the cocharacter space of
a maximal split torus: the reflection in a relative root is realized by a rational point of the
normalizer (Borel–Tits), which acts isometrically. -/
theorem rootSet_of_splitApartment (h : SplitApartmentStatement.{i,x,y,r,u,w}) :
    RootSetStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N _ _ ht _ Y
  obtain ⟨Z⟩ := h ht Y
  have := Z.maximal.isSplitSubtorus.mono
  obtain ⟨J, _, Q, _, hcr, -, hroots, hweyl, -⟩ :=
    relativeRootSystem F Y.C.G Y.C.redG Z.torus Z.incl Z.maximal
  have := hcr
  have hroot : ∀ β (hβ : β ∈ relativeRoots Z.incl), ∃ j, Q.root j = ⟨toRat β, toRat_mem_ratSpan hβ⟩ := by
    intro β hβ
    have hmem : toRat β ∈ Subtype.val '' Set.range Q.root := hroots ▸ ⟨β, hβ, rfl⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmem
    exact ⟨j, Subtype.ext hj⟩
  have hrefl : ∀ α ∈ relativeRoots Z.incl, ∃ n : normalizerPoints Z.incl,
      Z.charVector (toRat (weylAction Z.incl n α)) = -Z.charVector (toRat α) ∧
      ∀ β ∈ relativeRoots Z.incl, ∃ m : ℤ,
        Z.charVector (toRat (weylAction Z.incl n β)) =
          Z.charVector (toRat β) - m • Z.charVector (toRat α) := by
    intro α hα
    obtain ⟨j, hj⟩ := hroot α hα
    have hmem : RootPairing.Equiv.weightHom Q (RootPairing.Equiv.reflection Q j) ∈
        (relativeWeylAction Z.incl).range :=
      hweyl ▸ Subgroup.mem_map_of_mem _ (Q.reflection_mem_weylGroup j)
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    have hw' : ∀ β (hβ : β ∈ relativeRoots Z.incl),
        toRat (weylAction Z.incl n β) =
          ((Q.reflection j ⟨toRat β, toRat_mem_ratSpan hβ⟩ : relativeRootSpan Z.incl) :
            ℚ ⊗[ℤ] characterLattice Z.torus) := by
      intro β hβ
      rw [← RootPairing.Equiv.reflection_weightEquiv]
      change _ = ((RootPairing.Equiv.weightHom Q (RootPairing.Equiv.reflection Q j))
        ⟨toRat β, toRat_mem_ratSpan hβ⟩ : ℚ ⊗[ℤ] characterLattice Z.torus)
      rw [← hw, relativeWeylAction_mk_toRat (hα := hβ)]
    refine ⟨n, ?_, fun β hβ => ?_⟩
    · rw [hw' α hα, ← hj, RootPairing.reflection_apply_self, Submodule.coe_neg, hj, map_neg]
    · obtain ⟨l, hl⟩ := hroot β hβ
      refine ⟨Q.pairingIn ℤ l j, ?_⟩
      rw [hw' β hβ, ← hl, Q.reflection_apply_root' ℤ, Submodule.coe_sub,
        Submodule.coe_smul_of_tower, hl, hj, map_sub, map_zsmul]
  have main : ∀ α' ∈ t.rootVectors e R, ∀ β' ∈ t.rootVectors e R,
      ∃ m : ℤ, 2 * ⟪β', α'⟫ / ⟪α', α'⟫ = m ∧ β' - (m : ℝ) • α' ∈ t.rootVectors e R := by
    intro α' hα' β' hβ'
    have hα0 : α' ≠ 0 := ((t.mem_rootVectors e).1 hα').1
    obtain ⟨α, hα, rfl⟩ := Z.mem_rootVectors_iff.1 hα'
    obtain ⟨β, hβ, rfl⟩ := Z.mem_rootVectors_iff.1 hβ'
    obtain ⟨n, hnα, hnβ⟩ := hrefl α hα
    obtain ⟨m, hm⟩ := hnβ β hβ
    have hiso := Z.inner_charVector_weylAction n β α
    rw [hm, hnα, ← Int.cast_smul_eq_zsmul ℝ, inner_neg_right, inner_sub_left,
      real_inner_smul_left] at hiso
    have hne : ⟪Z.charVector (toRat α), Z.charVector (toRat α)⟫ ≠ 0 :=
      inner_self_ne_zero.2 hα0
    refine ⟨m, ?_, ?_⟩
    · rw [div_eq_iff hne]
      linarith
    · rw [Int.cast_smul_eq_zsmul, ← hm]
      exact Z.mem_rootVectors_iff.2 ⟨_, weylAction_mapsTo_relativeRoots Z.incl n hβ, rfl⟩
  refine ⟨fun h0 => ((t.mem_rootVectors e).1 h0).1 rfl, fun α hα β hβ => ?_,
    fun α hα β hβ => ?_⟩
  · obtain ⟨m, hm, hmem⟩ := main α hα β hβ
    rwa [hm]
  · obtain ⟨m, hm, -⟩ := main α hα β hβ
    exact ⟨m, hm⟩

end Langlands.Endoscopy.Weighted.Facet
