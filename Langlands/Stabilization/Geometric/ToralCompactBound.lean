import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.GroupScheme.Lie.SemisimpleNilpotentMatrix
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness

/-! # Bounding a commuting semisimple family by its conjugacy invariants -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Langlands.GroupScheme Langlands.Endoscopy.LieKernel Topology
open scoped Matrix Matrix.Norms.Elementwise Classical

universe u
namespace Langlands.Stabilization.Geometric.ToralCompactBound

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) k

def lower (A : Mat) : Fin n → k := fun i => A.charpoly.coeff i

theorem span_semisimple {S : Set Mat}
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (hs : ∀ x ∈ S, Lie.IsGeometricallySemisimpleMatrix x)
    {x : Mat} (hx : x ∈ Submodule.span k S) : Lie.IsGeometricallySemisimpleMatrix x := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero => exact Lie.isGeometricallySemisimpleMatrix_zero
  | smul c _ _ h => exact h.smul c
  | add a b ha hb h₁ h₂ =>
    have hab : Commute a b := Commute.span_left
      (fun z hz => Commute.span_right (hc z hz) b hb) a ha
    let f := (algebraMap k (AlgebraicClosure k)).mapMatrix (m := Fin n)
    change Module.End.IsSemisimple (Matrix.toLin' (f (a + b)))
    rw [map_add,map_add]
    exact Module.End.IsSemisimple.add_of_commute ((hab.map f).map Matrix.toLinAlgEquiv') h₁ h₂

omit [CharZero k] in
theorem lower_zero {x : Mat} (hs : Lie.IsGeometricallySemisimpleMatrix x)
    (h : lower x = 0) : x = 0 := by
  have hd := x.charpoly_natDegree_eq_dim
  rw [Fintype.card_fin] at hd
  have he : x.charpoly = Polynomial.X ^ n := by
    ext i
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy i n with hi | rfl | hi
    · simpa only [hi.ne,↓reduceIte] using
        (show x.charpoly.coeff i = 0 from congrFun h ⟨i,hi⟩)
    · simpa only [hd,↓reduceIte] using x.charpoly_monic.coeff_natDegree
    · rw [ite_eq_right hi.ne',Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  apply hs.eq_zero_of_isNilpotent
  exact ⟨n,by simpa only [he,map_pow,Polynomial.aeval_X] using x.aeval_self_charpoly⟩

end Langlands.Stabilization.Geometric.ToralCompactBound

namespace Langlands.Stabilization.Geometric.ToralCompactBound
variable {k : Type u} [NontriviallyNormedField k] [ProperSpace k] [CharZero k] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) k

theorem compact_matrices {S : Set Mat}
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (hs : ∀ x ∈ S, Lie.IsGeometricallySemisimpleMatrix x)
    {K : Set Mat} (hK : IsCompact K) :
    ∃ B : Set Mat, IsCompact B ∧ ∀ x ∈ S, (∃ y ∈ K, y.charpoly = x.charpoly) → x ∈ B := by
  let E := Submodule.span k S
  let : ProperSpace E := FiniteDimensional.proper k E
  let h : E → Fin n → k := fun x => lower x.val
  have hl : Continuous (lower (k := k) (n := n)) :=
    continuous_pi fun i => BaseChange.continuous_matrix_charpoly_coeff i.val
  have hh (a : k) (ha : a ≠ 0) (w : E) (i : Fin n) :
      h (a • w) i = a ^ (n - i.val) * h w i := by
    change (a • w.val).charpoly.coeff i = _ * w.val.charpoly.coeff i
    rw [BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots ha,Polynomial.coeff_scaleRoots,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,mul_comm]
  have h0 (w : E) (hw : h w = 0) : w = 0 :=
    Subtype.ext (lower_zero (span_semisimple hc hs w.property) hw)
  have hB := CartanProper.isCompact_preimage h (hl.comp continuous_subtype_val) hh h0 (hK.image hl)
  refine ⟨_,hB.image continuous_subtype_val,?_⟩
  rintro x hx ⟨y,hy,he⟩
  refine ⟨⟨x,Submodule.subset_span hx⟩,⟨y,hy,?_⟩,rfl⟩
  change lower y = lower x
  unfold lower
  rw [he]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : G →* GL (Fin n) k) (hρ : IsClosedEmbedding ρ) (T : Subgroup G)
    (hc : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
    (hs : ∀ x ∈ T, Lie.IsGeometricallySemisimpleMatrix (ρ x).val)

include hρ hc hs in
theorem compact_classes {K : Set G} (hK : IsCompact K) :
    ∃ B : Set G, IsCompact B ∧ ∀ x ∈ T, (∃ y ∈ K, IsConj x y) → x ∈ B := by
  let r : G → Mat := fun g => (ρ g).val
  have hr : Continuous r := Units.continuous_val.comp hρ.continuous
  let S := r '' (T : Set G)
  have comm : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ((hc x hx y hy).map ρ).map (Units.coeHom Mat)
  have semi : ∀ x ∈ S, Lie.IsGeometricallySemisimpleMatrix x :=
    Set.forall_mem_image.mpr hs
  let K' : Set G := K ∪ (fun z => z⁻¹) '' K
  have hK' : IsCompact (r '' K') := (hK.union (hK.image continuous_inv)).image hr
  obtain ⟨B,hB,hb⟩ := compact_matrices (S := S) comm semi
    hK'
  have bound (x : G) (hx : x ∈ T) (y : G) (hy : y ∈ K ∪ (fun z => z⁻¹) '' K)
      (he : IsConj x y) : r x ∈ B := by
    refine hb _ ⟨x,hx,rfl⟩ ⟨r y,⟨y,hy,rfl⟩,?_⟩
    obtain ⟨g,rfl⟩ := isConj_iff.mp he
    simp only [r,map_mul,map_inv,Units.val_mul,Matrix.coe_units_inv,Matrix.charpoly_units_conj]
  have he : IsClosedEmbedding (Units.embedProduct Mat ∘ ρ) :=
    Units.isClosedEmbedding_embedProduct.comp hρ
  refine ⟨_,he.isCompact_preimage (hB.prod (hB.image MulOpposite.opHomeomorph.continuous)),?_⟩
  rintro x hx ⟨y,hy,hxy⟩
  have hi : IsConj x⁻¹ y⁻¹ := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp hxy
    exact isConj_iff.mpr ⟨g,conj_inv.symm⟩
  refine ⟨bound x hx y (Or.inl hy) hxy,⟨r x⁻¹, bound x⁻¹ (T.inv_mem hx) y⁻¹
    (Or.inr ⟨y,hy,rfl⟩) hi,?_⟩⟩
  simp only [r,map_inv]
  rfl

end Langlands.Stabilization.Geometric.ToralCompactBound
