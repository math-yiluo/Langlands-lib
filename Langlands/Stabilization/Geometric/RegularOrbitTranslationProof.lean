import Langlands.Stabilization.Geometric.RegularOrbitTranslation
import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.GroupScheme.Reductive.CenterMultiplicativeTypeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Stabilization.Geometric.CentralTranslates

/-! # Central multiplication on strongly regular stable classes: the proof -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.LinearAlgebra
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

section Field

variable {k : Type u} [Field k] [CharZero k] {M : MultipleGroup k}

/-- The rational points of the centre of a multiple group are semisimple in every component. -/
theorem Centre.semisimple_onPoints (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp) :
    (M.component i).Semisimple (C.onPoints i z) := by
  have hZ : IsMultiplicativeType C.Z.toGrp :=
    centerMultiplicativeType k (M.component i).G C.Z.toGrp (C.embed i)
      (M.component i).reductive ⟨C.closed i, (C.represents i).2⟩
  intro n ρ
  rw [Centre.onPoints, rationalPoints.map_apply,
    ← MatrixRepresentation.rationalMatrix_restrict ρ (C.embed i) z,
    JordanComponents.rationalMatrix_eq_affineMatrix]
  let := (M.component i).reductive.isAffineHom
  let : IsAffineHom C.Z.toGrp.X.hom := by
    have : IsClosedImmersion (C.embed i).hom.hom.left := C.closed i
    rw [← Over.w (C.embed i).hom.hom]
    infer_instance
  let := isAffine_of_isAffineHom C.Z.toGrp.X.hom
  let f : CommAlgCat.of k k ⟶ CommAlgCat.of k (AlgebraicClosure k) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType C.Z.toGrp hZ
    (ρ.restrict (C.embed i)) ((algSpec _).map f.op ≫ rationalPointEquiv k C.Z.toGrp.X z)
  rw [MatrixRepresentation.affineMatrix_naturality] at h
  exact h

/-- A rational point of the centre lies in the centre functor at the base. -/
theorem Centre.mem_center_onPoints (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp) :
    C.onPoints i z ∈ (Langlands.GroupScheme.center (M.component i).G).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
  rw [← (C.represents i).2]
  exact ⟨z, rfl⟩

theorem Centre.semisimple_mul (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp)
    {s : (M.component i).points} (hs : (M.component i).Semisimple s) :
    (M.component i).Semisimple (C.onPoints i z * s) :=
  (C.semisimple_onPoints i z).mul_of_commute hs (C.commute_onPoints i z s)

theorem Centre.hasSemisimplePart_mul (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp)
    {x s : (M.component i).points} (hx : (M.component i).HasSemisimplePart x s) :
    (M.component i).HasSemisimplePart (C.onPoints i z * x) (C.onPoints i z * s) :=
  hx.mul_central (C.semisimple_onPoints i z) (C.commute_onPoints i z)

/-- Multiplying by a rational central point does not change the centralizer functor. -/
theorem Centre.pointCentralizer_mul (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp)
    (x : (M.component i).points) :
    (M.component i).G.pointCentralizer (C.onPoints i z * x) =
      (M.component i).G.pointCentralizer x := by
  ext T g
  rw [(M.component i).G.mem_pointCentralizer, (M.component i).G.mem_pointCentralizer,
    MonObj.comp_mul]
  have hc : Commute (SemiCartesianMonoidalCategory.toUnit T ≫ C.onPoints i z) g :=
    C.mem_center_onPoints i z T (SemiCartesianMonoidalCategory.toUnit T) g
  rw [← mul_assoc, ← hc.eq, mul_assoc, mul_assoc, mul_right_inj]

theorem Centre.stronglyRegular_mul (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp)
    {x : (M.component i).points} (hx : (M.component i).StronglyRegular x) :
    (M.component i).StronglyRegular (C.onPoints i z * x) := by
  refine ⟨C.semisimple_mul i z hx.1, ?_⟩
  let A := Descent.fullCentralizer (M.component i).reductive (C.onPoints i z * x)
  let B := Descent.fullCentralizer (M.component i).reductive x
  have h : SubgroupFunctor.range A.hom = SubgroupFunctor.range B.hom := by
    rw [A.represents.2, B.represents.2, C.pointCentralizer_mul]
  exact IsTorus.of_iso (A.closed.sourceIsoOfRangeEq B.closed h) hx.2

/-- Conjugacy is unchanged by multiplying both sides by a central element. -/
theorem isConj_mul_left_of_central {N : Type*} [Group N] {u : N} (hu : ∀ h, Commute u h)
    {a b : N} : IsConj (u * a) (u * b) ↔ IsConj a b := by
  simp only [isConj_iff]
  refine exists_congr fun g => ?_
  rw [← mul_assoc g u a, ← (hu g).eq, mul_assoc u g a, mul_assoc u (g * a), mul_right_inj]

theorem Centre.isConj_comp_mul_iff (C : Centre M) (i : M.Index) (z : rationalPoints C.Z.toGrp)
    (x : (M.component i).points) {T : Over (Spec (CommRingCat.of k))}
    (a : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) (t : T ⟶ (M.component i).G.X) :
    IsConj (a ≫ (C.onPoints i z * x)) (t * (a ≫ (C.onPoints i z * x))) ↔
      IsConj (a ≫ x) (t * (a ≫ x)) := by
  have hu : ∀ h, Commute (a ≫ C.onPoints i z) h := C.mem_center_onPoints i z T a
  rw [MonObj.comp_mul, ← mul_assoc t, ← (hu t).eq, mul_assoc (a ≫ C.onPoints i z) t]
  exact isConj_mul_left_of_central hu

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GlobalCentre

variable (Q : GlobalCentre G)

theorem translatePoint_inv_cancel (z : rationalPoints Q.Z.toGrp) (x : G.Points S) :
    Q.translatePoint S z⁻¹ (Q.translatePoint S z x) = x := by
  rw [← Q.translatePoint_mul, inv_mul_cancel, Q.translatePoint_one]

theorem translatePoint_cancel_inv (z : rationalPoints Q.Z.toGrp) (x : G.Points S) :
    Q.translatePoint S z (Q.translatePoint S z⁻¹ x) = x := by
  rw [← Q.translatePoint_mul, mul_inv_cancel, Q.translatePoint_one]

theorem regularModTorus_translatePoint (z : rationalPoints Q.Z.toGrp) {x : G.Points S}
    (hx : Z.RegularModTorus x) : Z.RegularModTorus (Q.translatePoint S z x) := by
  intro w
  obtain ⟨h₁, h₂⟩ := hx w
  refine ⟨(Q.localCentre w.val).stronglyRegular_mul (x.1 w) (Q.rationalAt w.val z) h₁, ?_⟩
  intro a t ht
  exact h₂ t (((Q.localCentre w.val).isConj_comp_mul_iff (x.1 w) (Q.rationalAt w.val z)
    (x.2 w) a _).mp ht)

theorem translate_mem_semisimpleClasses (z : Q.boundedOutside S) {d : Set (G.Points S)}
    (hd : d ∈ ζ.semisimpleClasses (Z.domain S)) :
    Q.translatePoint S z.val '' d ∈ ζ.semisimpleClasses (Z.domain S) := by
  obtain ⟨j, s, rfl, hss, hζ⟩ := hd
  refine ⟨j, ⟨Q.atIndices S j z.val * s.val, mul_mem (Q.atIndices_mem_domain Z j z.2) s.2⟩,
    Q.translatePoint_orbit Z z j s, fun v => ?_, fun t ht => hζ t ?_⟩
  · exact (Q.localCentre v.val).semisimple_mul (j v) (Q.rationalAt v.val z.val) (hss v)
  · obtain ⟨h, hh⟩ := ht
    refine ⟨h, ?_⟩
    have hc : MulAut.conj (h : G.ComponentPoints S j) (Q.atIndices S j z.val) =
        Q.atIndices S j z.val := by
      rw [MulAut.conj_apply, ← (Q.commute_atIndices S j z.val h.val).eq, mul_inv_cancel_right]
    change Z.embedAt S j t * (Q.atIndices S j z.val * s.val) =
      MulAut.conj (h : G.ComponentPoints S j) (Q.atIndices S j z.val * s.val) at hh
    rw [map_mul, hc, ← mul_assoc, ← (Q.commute_atIndices S j z.val (Z.embedAt S j t)).eq,
      mul_assoc, mul_right_inj] at hh
    exact hh

theorem translate_hasSemisimpleClass (z : Q.boundedOutside S) {c d : Set (G.Points S)}
    (h : Z.HasSemisimpleClass (Z.domain S) c d) :
    Z.HasSemisimpleClass (Z.domain S) (Q.translatePoint S z.val '' c)
      (Q.translatePoint S z.val '' d) := by
  obtain ⟨j, x, s, rfl, rfl, hxs⟩ := h
  exact ⟨j, ⟨_, mul_mem (Q.atIndices_mem_domain Z j z.2) x.2⟩,
    ⟨_, mul_mem (Q.atIndices_mem_domain Z j z.2) s.2⟩,
    Q.translatePoint_orbit Z z j x, Q.translatePoint_orbit Z z j s,
    fun v => (Q.localCentre v.val).hasSemisimplePart_mul (j v) (Q.rationalAt v.val z.val) (hxs v)⟩

/-- The image of an orbital class under translation by a bounded central element. -/
def translateOrbital (z : Q.boundedOutside S) (c : ζ.OrbitalClass S) : ζ.OrbitalClass S :=
  ⟨Q.translatePoint S z.val '' c.val, by
    obtain ⟨s, hs⟩ := c.2
    exact ⟨⟨_, Q.translate_mem_semisimpleClasses z s.2⟩, Q.translate_hasSemisimpleClass z hs⟩⟩

/-- Translation by a bounded central element permutes the orbital classes. -/
def translateOrbitalEquiv (z : Q.boundedOutside S) : ζ.OrbitalClass S ≃ ζ.OrbitalClass S where
  toFun := Q.translateOrbital z
  invFun := Q.translateOrbital z⁻¹
  left_inv c := Subtype.ext (by
    change Q.translatePoint S z.val⁻¹ '' (Q.translatePoint S z.val '' c.val) = c.val
    rw [Set.image_image]
    simp only [Q.translatePoint_inv_cancel, Set.image_id'])
  right_inv c := Subtype.ext (by
    change Q.translatePoint S z.val '' (Q.translatePoint S z.val⁻¹ '' c.val) = c.val
    rw [Set.image_image]
    simp only [Q.translatePoint_cancel_inv, Set.image_id'])

end GlobalCentre

theorem regularOrbitTranslation (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F)) (Q : GlobalCentre G)
    (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S) :
    RegularOrbitTranslationStatement F G Z ζ S Q z δ := by
  let e : ζ.OrbitalClass S ≃ ζ.OrbitalClass S := Q.translateOrbitalEquiv z
  let δ' : ζ.RegularStableClass S :=
    { orbits := δ.orbits.map e.toEmbedding
      nonempty := δ.nonempty.map
      regular := by
        intro c' hc' x' hx'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hc'
        obtain ⟨x, hx, rfl⟩ := hx'
        exact Q.regularModTorus_translatePoint z.val (δ.regular c hc x hx)
      related := by
        intro c' hc' x' hx' d' hd' y' hy'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hc'
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hd'
        obtain ⟨x, hx, rfl⟩ := hx'
        obtain ⟨y, hy, rfl⟩ := hy'
        exact Q.stableRelated_translatePoint z.val (δ.related c hc x hx d hd y hy)
      complete := by
        intro c' hc' x' hx' d' y' hy' hr
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hc'
        obtain ⟨x, hx, rfl⟩ := hx'
        have hr' := Q.stableRelated_translatePoint z.val⁻¹ hr
        rw [Q.translatePoint_inv_cancel] at hr'
        have hy : Q.translatePoint S z.val⁻¹ y' ∈ (e.symm d').val := ⟨y', hy', rfl⟩
        rw [Finset.mem_map_equiv]
        exact δ.complete c hc x hx (e.symm d') _ hy hr' }
  exact ⟨δ', e.subtypeEquiv fun c => (Finset.mem_map' e.toEmbedding).symm, fun c => rfl⟩

end Langlands.Stabilization.Geometric
