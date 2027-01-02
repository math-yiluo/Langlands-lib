import Langlands.Endoscopy.MW.NormTransport
import Langlands.Endoscopy.MW.RegularTransportProof
import Langlands.Endoscopy.MW.CentralTransportProof

/-! # Transporting the source of a norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

namespace NormTransport
open private CentralFibre.points_match CentralFibre.adjoint_match from
  Langlands.Endoscopy.MW.CentralTransportProof

variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
  {α : G ≅ G} {β : H ≅ H} {θ : J ≅ J} {E : G ≅ H} {s : rationalPoints H}
  (hE : α ≪≫ E = E ≪≫ adjointAt β s)

local notation "φ" => rationalPoints.mapEquiv E
local notation "Φ" => shift E s

theorem shift_apply (E : G ≅ H) (s : rationalPoints H) (x : rationalPoints G) :
    shift E s x = rationalPoints.mapEquiv E x * s := rfl

include hE in
theorem conj (x y : rationalPoints G) : Φ ((rationalTwist α).conj x y) =
    (rationalTwist β).conj (φ x) (Φ y) := by
  change φ (x⁻¹ * y * rationalPoints.mapEquiv α x) * s =
    (φ x)⁻¹ * (φ y * s) * rationalPoints.mapEquiv β (φ x)
  rw [map_mul, map_mul, map_inv, CentralFibre.points_match hE]
  group

include hE in
theorem match_adjoint (x : rationalPoints G) :
    adjointAt α x ≪≫ E = E ≪≫ adjointAt β (Φ x) := CentralFibre.adjoint_match hE x

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  (N : NormChart α θ)

omit [IsAffineHom H.X.hom] in
private theorem intertwine (hE : α ≪≫ E = E ≪≫ adjointAt β s) :
    E.hom ≫ (adjointAt β (Φ N.e)).hom = N.a.groupIso.hom ≫ E.hom := by
  rw [N.pinned]
  exact congrArg Iso.hom (match_adjoint hE N.e).symm

/-- The pinned automorphism on the transported pinning uses the original torus map. -/
def movedAut (hE : α ≪≫ E = E ≪≫ adjointAt β s) :
    (N.P.mapGroupIso E).Iso (N.P.mapGroupIso E) where
  groupIso := adjointAt β (Φ N.e)
  torusIso := N.a.torusIso
  indexEquiv := N.a.indexEquiv
  root_eq := N.a.root_eq
  coroot_eq := N.a.coroot_eq
  simple_iff := N.a.simple_iff
  square := by
    change (N.P.inclusion ≫ E.hom) ≫ (adjointAt β (Φ N.e)).hom =
      CommGroupScheme.groupHom N.a.torusIso.hom ≫ N.P.inclusion ≫ E.hom
    rw [Category.assoc, intertwine N hE, ← Category.assoc, N.a.square, Category.assoc]
  rootVector_eq := by
    intro a
    change N.P.base.support at a
    change Lie.targetMapLinear (adjointAt β (Φ N.e)).hom (CommRingCat.of k)
      (Lie.targetMapLinear E.hom (CommRingCat.of k) (N.P.pinning.rootVector a)) =
      Lie.targetMapLinear E.hom (CommRingCat.of k) (N.P.pinning.rootVector
        ⟨N.a.indexEquiv a, (N.a.simple_iff a).mp a.property⟩)
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, intertwine N hE,
      Lie.targetMapLinear_comp, LinearMap.comp_apply, N.a.rootVector_eq]

/-- Keep both abstract tori, postcomposing the source inclusion with the comparison. -/
def move (hE : α ≪≫ E = E ≪≫ adjointAt β s) : NormChart β θ where
  P := N.P.mapGroupIso E
  Q := N.Q
  e := Φ N.e
  e' := N.e'
  a := movedAut N hE
  pinned := rfl
  central := N.central
  ξ := N.ξ
  onto := N.onto
  kernel := N.kernel
  torusAffine := N.torusAffine
  torusFinite := N.torusFinite

local notation "M" => move N hE

theorem source (t : rationalPoints N.P.torus.toGrp) : (M).sourceT t = φ (N.sourceT t) := by
  change t ≫ (N.P.inclusion ≫ E.hom).hom.hom = (t ≫ N.P.inclusion.hom.hom) ≫ E.hom.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

private theorem normalize (x : rationalPoints G) (t u : rationalPoints N.P.torus.toGrp) :
    (φ x)⁻¹ * (M).sourceT t * φ x = (M).sourceT u ↔ x⁻¹ * N.sourceT t * x = N.sourceT u := by
  rw [source, source, ← map_inv, ← map_mul, ← map_mul, MulEquiv.apply_eq_iff_eq]

private theorem fixed (x : rationalPoints G) :
    (rationalTwist β).conj (φ x) (M).e = (M).e ↔ (rationalTwist α).conj x N.e = N.e := by
  change (rationalTwist β).conj (φ x) (Φ N.e) = Φ N.e ↔ _
  rw [← conj hE, Equiv.apply_eq_iff_eq]

theorem weyl : (M).WeylCompatibility ↔ N.WeylCompatibility := by
  constructor
  · intro h y hy hy'
    obtain ⟨z, hz, ht⟩ := h y hy hy'
    obtain ⟨x, rfl⟩ := (φ).surjective z
    refine ⟨x, (fixed hE N x).mp hz, fun t => ?_⟩
    obtain ⟨u, hu, h'⟩ := ht t
    exact ⟨u, (normalize hE N x t u).mp hu, h'⟩
  · intro h y hy hy'
    obtain ⟨x, hx, ht⟩ := h y hy hy'
    refine ⟨φ x, (fixed hE N x).mpr hx, fun t => ?_⟩
    obtain ⟨u, hu, h'⟩ := ht t
    exact ⟨u, (normalize hE N x t u).mpr hu, h'⟩

private theorem orbit (x : rationalPoints G) (t : rationalPoints N.P.torus.toGrp) :
    (rationalTwist β).conj (φ x) ((M).sourceT t * (M).e) =
      Φ ((rationalTwist α).conj x (N.sourceT t * N.e)) := by
  rw [conj hE, source, shift_apply, map_mul, mul_assoc]
  rfl

theorem related (δ : rationalPoints J) (p : rationalPoints G) :
    (M).Related δ (Φ p) ↔ N.Related δ p := by
  constructor
  · rintro ⟨t, z, y, hz, hy⟩
    obtain ⟨x, rfl⟩ := (φ).surjective z
    exact ⟨t, x, y, (Φ).injective ((orbit hE N x t).symm.trans hz), hy⟩
  · rintro ⟨t, x, y, hx, hy⟩
    exact ⟨t, φ x, y, (orbit hE N x t).trans (congrArg Φ hx), hy⟩

theorem strong (δ : rationalPoints J) : (M).Strong δ ↔ N.Strong δ := by
  have reg (x : rationalPoints G) := (regularTransport α β E x (Φ x)
    (match_adjoint hE x)).2.2.2
  constructor
  · rintro ⟨z, hz, hr⟩
    obtain ⟨x, rfl⟩ := (Φ).surjective z
    exact ⟨x, (related hE N δ x).mp hz, (reg x).mpr hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨Φ x, (related hE N δ x).mpr hx, (reg x).mp hr⟩

end NormTransport
open NormTransport

theorem normTransport : NormTransportStatement.{u} := by
  intro k _ G H J _ _ _ α β θ E s hE
  refine ⟨NormTransport.conj hE, fun N => ⟨move N hE, ?_, rfl, weyl hE N,
    related hE N, strong hE N⟩⟩
  exact ⟨rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

end Langlands.Endoscopy.MW
