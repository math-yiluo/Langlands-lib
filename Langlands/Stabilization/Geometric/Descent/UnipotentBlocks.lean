import Langlands.GroupScheme.BaseChangeReflection
import Langlands.Stabilization.Geometric.Descent.UnipotentDistributions

/-! # Detecting unipotent distributions by their semisimple part -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {F : Type u} [Field F] [CharZero F] {M : MultipleGroup F}

/-- A common central point is carried to the same point in every component
by geometric conjugacy through the frames. -/
theorem MultipleGroup.GeometricallyConjugate.eq_embed_iff
    {i j : M.Index} {x : (M.component i).points} {y : (M.component j).points}
    (h : M.GeometricallyConjugate (i := i) (j := j) x y)
    (Z : CentralTorus M) (z : rationalPoints Z.Z.toGrp) :
    x = rationalPoints.map (Z.embed i) z ↔ y = rationalPoints.map (Z.embed j) z := by
  let a : barSpec F ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk (barSpec F).hom
  have hfpqc := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Surjective (algebraBaseMap F (AlgebraicClosure F)) := hfpqc.1
  have : Flat (algebraBaseMap F (AlgebraicClosure F)) := hfpqc.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap F (AlgebraicClosure F))
  have : Epi a := Over.epi_of_epi_left _
  obtain ⟨f, hf, _⟩ := M.isClass
  let e := (f.ψ i j).toFun (𝟙 (barSpec F))
  have ht : e (a ≫ rationalPoints.map (Z.embed j) z) =
      a ≫ rationalPoints.map (Z.embed i) z := by
    simp only [rationalPoints.map_apply, ← Category.assoc]
    exact Z.compatible f hf i j _ _
  have hz : a ≫ rationalPoints.map (Z.embed i) z ∈
      (GroupScheme.center (M.component i).G).carrier (barSpec F) := by
    rw [rationalPoints.map_apply, ← Category.assoc]
    exact Z.central i _ _
  have heq {t : barSpec F ⟶ (M.component i).G.X}
      (ht' : IsConj (a ≫ rationalPoints.map (Z.embed i) z) t) :
      t = a ≫ rationalPoints.map (Z.embed i) z := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp ht'
    rw [← (commute_of_mem_center hz g).eq, mul_inv_cancel_right]
  have hc : IsConj (a ≫ x) (e (a ≫ y)) := h f hf
  constructor
  · intro hx
    rw [hx] at hc
    exact (cancel_epi a).mp (e.injective ((heq hc).trans ht.symm))
  · intro hy
    rw [hy, ht] at hc
    exact (cancel_epi a).mp (heq hc.symm)

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GlobalCentralTorus

theorem conj_embedAt (Z : GlobalCentralTorus G) (j : G.Indices S)
    (h : G.ComponentPoints S j) (z : Z.Points S) :
    MulAut.conj h (Z.embedAt S j z) = Z.embedAt S j z := by
  rw [MulAut.conj_apply]
  funext v
  have hc : Commute (Z.embedAt S j z v) (h v) :=
    commute_of_mem_center ((Z.localTorus v.val).central (j v) _ (z v)) _
  simp only [Pi.mul_apply, Pi.inv_apply, ← hc.eq, mul_inv_cancel_right]

theorem isIdentityClass_iff_mem_range {c : ζ.SS S} {p : G.Points S} (hp : p ∈ c.val) :
    Z.IsIdentityClass (Z.domain S) c.val ↔ p.2 ∈ (Z.embedAt S p.1).range := by
  constructor
  · rintro ⟨j, hj⟩
    rw [hj] at hp
    obtain ⟨z, h, rfl⟩ := hp
    exact ⟨z, by simp⟩
  · obtain ⟨j, x, hx, _⟩ := c.property
    rw [hx] at hp ⊢
    obtain ⟨w, h, rfl⟩ := hp
    rintro ⟨z, hz⟩
    have he : x.val = Z.embedAt S j (w⁻¹ * z) := by
      apply (MulAut.conj h.val).injective
      rw [conj_embedAt, map_mul, map_inv]
      exact (inv_mul_eq_iff_eq_mul.mpr hz).symm
    refine ⟨j, ?_⟩
    rw [he]
    generalize w⁻¹ * z = u
    ext p
    constructor
    · rintro ⟨z', g, rfl⟩
      exact ⟨z' * u, g, by rw [conj_embedAt, map_mul, map_one, mul_one]⟩
    · rintro ⟨z', g, rfl⟩
      exact ⟨z' * u⁻¹, g, by rw [conj_embedAt, map_mul, map_inv, inv_mul_cancel_right,
        map_one, mul_one]⟩

namespace Character

theorem identity_iff_of_mem_stablePart {c d : ζ.SS S} (hd : d ∈ ζ.stablePart S c) :
    Z.IsIdentityClass (Z.domain S) c.val ↔ Z.IsIdentityClass (Z.domain S) d.val := by
  obtain ⟨x, y, hx, hy, h⟩ := hd
  rw [isIdentityClass_iff_mem_range hx, isIdentityClass_iff_mem_range hy]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, funext fun v =>
      ((h v).eq_embed_iff (Z.localTorus v.val) (z v) |>.mp (congrFun hz.symm v)).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, funext fun v =>
      ((h v).eq_embed_iff (Z.localTorus v.val) (z v) |>.mpr (congrFun hz.symm v)).symm⟩

/-- The semisimple part contains the identity of some quotient component. -/
def IsUnipotentPart (ζ : Z.Character) (S : Finset (Place F)) (p : ζ.Part S) : Prop :=
  ∃ c ∈ p.val, Z.IsIdentityClass (Z.domain S) c.val

theorem isUnipotentPart_iff {p : ζ.Part S} {c : ζ.SS S} (hc : c ∈ p.val) :
    ζ.IsUnipotentPart S p ↔ Z.IsIdentityClass (Z.domain S) c.val := by
  refine ⟨?_, fun h => ⟨c, hc, h⟩⟩
  rintro ⟨d, hd, h⟩
  obtain ⟨b, hb⟩ := p.property
  rw [← hb] at hc hd
  exact (identity_iff_of_mem_stablePart hc).mp ((identity_iff_of_mem_stablePart hd).mpr h)

end Character
end GlobalCentralTorus

namespace DistributionBasis

variable {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

theorem mem_Γunip_iff_part (a : D.Γ) : a ∈ D.Γunip ↔ ζ.IsUnipotentPart S a.1 :=
  (GlobalCentralTorus.Character.isUnipotentPart_iff (D.liesOver a)).symm

theorem unipPart_eq_top {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) :
    D.unipPart p = ⊤ := by
  apply top_unique
  intro x _
  rw [unipPart, Module.Basis.mem_span_image]
  exact fun i _ => (D.mem_Γunip_iff_part ⟨p, i⟩).mpr hp

theorem unipPart_eq_bot {p : ζ.Part S} (hp : ¬ ζ.IsUnipotentPart S p) :
    D.unipPart p = ⊥ := by
  have he : {i | (⟨p, i⟩ : D.Γ) ∈ D.Γunip} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hp ((D.mem_Γunip_iff_part ⟨p, i⟩).mp hi)
  rw [unipPart, he, Set.image_empty, Submodule.span_empty]

theorem mem_ΔEunipSupport_iff_part (b : D.ΔE) :
    b ∈ D.ΔEunipSupport ↔ ζ.IsUnipotentPart S b.1 := by
  change D.B b.1 b.2 ∈ D.unipPart b.1 ↔ _
  constructor
  · intro hb
    by_contra hp
    rw [D.unipPart_eq_bot hp, Submodule.mem_bot] at hb
    exact (D.B b.1).ne_zero b.2 hb
  · intro hp
    rw [D.unipPart_eq_top hp]
    exact Submodule.mem_top

end DistributionBasis
end Langlands.Stabilization.Geometric
