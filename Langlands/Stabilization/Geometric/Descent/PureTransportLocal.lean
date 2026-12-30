import Langlands.Stabilization.Geometric.Descent.PureTransportMaps
import Langlands.AlgebraicGeometry.PointTopology.FixedCoefficientDescentProof

/-! # Local points of the scheme of changes of pure representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.MW
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F K : Type u} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  {A : Component F} {p q : Cochain A} (c : ClosureMap F K)

local notation "R" => Over.map (algebraBaseMap F K)
local notation "L" => AlgebraicClosure K

/-- Restrict a coefficient point to the algebraic closure of the new field. -/
def scalarArrow (F K : Type u) [Field F] [Field K] [Algebra F K] :
    (Over.map (algebraBaseMap F K)).obj (barSpec K) ⟶ ringTest F K :=
  Over.homMk (barSpec K).hom rfl

omit [CharZero F] [CharZero K] in
theorem scalarArrow_gal (σ : Field.absoluteGaloisGroup K) :
    (R).map (galArrow σ) ≫ scalarArrow F K = scalarArrow F K :=
  Over.OverMorphism.ext (Over.w _)

omit [CharZero F] [CharZero K] in
theorem embed_injective {Y : Over (Spec (CommRingCat.of F))} {f g : barSpec F ⟶ Y}
    (h : c.embed ≫ f = c.embed ≫ g) : f = g := by
  let b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (AlgebraicClosure F)) := c.embed.left
  let : Algebra (AlgebraicClosure F) L := (Spec.preimage b).hom.toAlgebra
  have hb : algebraBaseMap (AlgebraicClosure F) L = b := Spec.map_preimage _
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc (AlgebraicClosure F) L
  have : Epi c.embed.left := by
    change Epi b
    rw [← hb]
    exact Flat.epi_of_flat_of_surjective _
  apply Over.OverMorphism.ext
  exact (cancel_epi c.embed.left).mp (congrArg Over.Hom.left h)

omit [CharZero F] in
private theorem fixed_descent {X : Over (Spec (CommRingCat.of F))}
    (x : (R).obj (barSpec K) ⟶ X)
    (h : ∀ σ : Field.absoluteGaloisGroup K, (R).map (galArrow σ) ≫ x = x) :
    ∃ t : ringTest F K ⟶ X, scalarArrow F K ≫ t = x := by
  let e : ringTest F L ≅ (R).obj (barSpec K) := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (Spec.map _ ≫ Spec.map _) = Spec.map _
    rw [Category.id_comp, ← Spec.map_comp]
    rfl)
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  let s := fun σ : L ≃ₐ[K] L => σ.toAlgHom.restrictScalars F
  have hs : ∀ z, z ∈ Set.range i ↔ ∀ σ : L ≃ₐ[K] L, s σ z = z :=
    fun z => InfiniteGalois.mem_range_algebraMap_iff_fixed z
  have hg (σ : L ≃ₐ[K] L) :
      ringTestMap F (s σ) ≫ e.hom = e.hom ≫ (R).map (galArrow σ) := by
    ext1
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl
  have hf : ∀ σ : L ≃ₐ[K] L, RingPoint.changeRing (s σ)
      (show RingPoint F X L from e.hom ≫ x) = e.hom ≫ x := by
    intro σ
    change ringTestMap F (s σ) ≫ e.hom ≫ x = _
    rw [← Category.assoc, hg, Category.assoc, h]
  obtain ⟨t, ht⟩ := ((fixedCoefficientDescent i i.injective s hs X).1 _).mpr hf
  have he : e.hom ≫ scalarArrow F K = ringTestMap F i := by
    ext1
    exact Category.id_comp _
  refine ⟨t, (cancel_epi e.hom).mp ?_⟩
  rw [← Category.assoc, he]
  exact ht

/-- Cohomology in the simply connected group after restriction to the new field. -/
def Related (c : ClosureMap F K) (p q : Cochain A) : Prop :=
  ∃ z : (R).obj (barSpec K) ⟶ A.sc.X, ∀ σ : Field.absoluteGaloisGroup K,
    z * (c.embed ≫ p (c.res σ)) = (c.embed ≫ q (c.res σ)) * ((R).map (galArrow σ) ≫ z)

namespace Transport

variable (P : Transport p q)

theorem point_of_related (h : Related c p q) : Nonempty (RingPoint F P.X K) := by
  obtain ⟨z, hz⟩ := h
  let x := (P.coord c.embed).symm z
  have hx : P.coord c.embed x = z := (P.coord c.embed).apply_symm_apply _
  suffices hf : ∀ σ : Field.absoluteGaloisGroup K, (R).map (galArrow σ) ≫ x = x by
    obtain ⟨t, _⟩ := fixed_descent x hf
    exact ⟨t⟩
  intro σ
  have ht := P.transition (c.res σ) c.embed x
  rw [hx, hz σ, ← c.commutes, mul_left_cancel_iff] at ht
  apply (P.coord ((R).map (galArrow σ) ≫ c.embed)).injective
  rw [P.natural, hx, ht]

/-- A coefficient point equipped with a lift through the chosen embedding. -/
structure Lift (c : ClosureMap F K) (P : Transport p q) (t : RingPoint F P.X K) where
  geom : barSpec F ⟶ P.X
  agrees : scalarArrow F K ≫ t = c.embed ≫ geom

namespace Lift

variable {c P} {t : RingPoint F P.X K} (u : Lift c P t)

def change : barSpec F ⟶ A.sc.X := P.coord (𝟙 _) u.geom

omit [CharZero K] in
theorem coord : P.coord c.embed (scalarArrow F K ≫ t) = c.embed ≫ u.change := by
  rw [u.agrees]
  have h := P.natural c.embed (𝟙 _) u.geom
  rw [Category.comp_id] at h
  exact h

omit [CharZero K] in
theorem restrict_adjust (σ : Field.absoluteGaloisGroup K) :
    c.embed ≫ adjust p u.change (c.res σ) = c.embed ≫ q (c.res σ) := by
  have h := P.transition (c.res σ) c.embed (scalarArrow F K ≫ t)
  rw [u.coord] at h
  have h' := P.natural ((R).map (galArrow σ)) c.embed (scalarArrow F K ≫ t)
  rw [← Category.assoc, scalarArrow_gal, u.coord, ← Category.assoc, c.commutes] at h'
  rw [h', Category.assoc] at h
  rw [adjust, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, h, mul_inv_cancel_right]

theorem matches_adjust {r : Cochain (baseComponent A K)} (hr : Matches c q r) :
    Matches c (adjust p u.change) r :=
  fun σ => (hr σ).trans (u.restrict_adjust σ).symm

end Lift
end Transport
end Langlands.Stabilization.Geometric.Descent.PureFamily
