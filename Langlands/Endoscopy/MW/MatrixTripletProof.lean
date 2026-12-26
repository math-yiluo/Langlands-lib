import Langlands.Endoscopy.MW.MatrixTriplet
import Langlands.Endoscopy.MW.PinnedTwistProof
import Langlands.Stabilization.Elliptic.DualModel.LGroup
import Langlands.GroupScheme.Reductive.StarActionContinuityProof
import Mathlib.Data.ZMod.QuotientGroup

/-! # Simultaneous block representation of the Weil action and dual twist -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.DualModelConstruction

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Parameter Nonstandard

attribute [local instance] geometricAffine

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}

namespace MatrixChart
variable {θ : G ≅ G} (C : MatrixChart d ρ θ)

/-- The semidirect product written in the chart. -/
def coordinates : LGroup d ρ.toMonoidHom →* C.L.group where
  toFun x := ⟨(C.R.rationalMatrix x.left * C.σ x.right, x.right), by
    rw [C.mem, mul_inv_cancel_right]
    exact ⟨_, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change (C.R.rationalMatrix 1 * C.σ 1, (1 : W)) = (1, 1)
    rw [map_one, map_one, one_mul]
  map_mul' x y := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change C.R.rationalMatrix (x.left * dualWeilAction d ρ.toMonoidHom x.right y.left) *
        C.σ (x.right * y.right) =
      C.R.rationalMatrix x.left * C.σ x.right * (C.R.rationalMatrix y.left * C.σ y.right)
    rw [map_mul, ← C.weil, map_mul]
    group

theorem bijective : Function.Bijective C.coordinates := by
  constructor
  · rintro ⟨x, w⟩ ⟨y, v⟩ h
    have h' : (C.R.rationalMatrix x * C.σ w, w) = (C.R.rationalMatrix y * C.σ v, v) :=
      congrArg Subtype.val h
    obtain ⟨hxy, rfl⟩ := Prod.mk.inj h'
    rw [C.faithful (mul_right_cancel hxy)]
  · rintro ⟨⟨g, w⟩, h⟩
    obtain ⟨x, hx⟩ := (C.mem g w).mp h
    refine ⟨⟨x,w⟩, Subtype.ext ?_⟩
    change (C.R.rationalMatrix x * C.σ w, w) = (g, w)
    rw [hx, inv_mul_cancel_right]

/-- The group isomorphism in matrix coordinates. -/
def equiv : LGroup d ρ.toMonoidHom ≃* C.L.group :=
  MulEquiv.ofBijective C.coordinates C.bijective

theorem dual_eq : C.L.dual = C.R.rationalMatrix.range := by
  ext g
  change (g, (1 : W)) ∈ C.L.group ↔ _
  rw [C.mem, map_one, inv_one, mul_one]

end MatrixChart

namespace MatrixRealization

/-- A commuting automorphism of finite order can be included as an extra
factor of any finite quotient supporting a group action. -/
private theorem extend {Γ A : Type} [Group Γ] [Group A] (f : Γ →* A) [Finite f.range]
    (a : A) (ha : IsOfFinOrder a) (hc : ∀ τ, Commute a (f τ)) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : Q →* A) (s : Γ →* Q) (p : Q),
      (∀ τ, φ (s τ) = f τ) ∧ φ p = a ∧ (∀ τ, Commute p (s τ)) ∧ f.ker ≤ s.ker := by
  let H := Subgroup.zpowers a
  have : Finite H := finite_zpowers.mpr ha
  have comm : ∀ x : H, ∀ y : f.range, Commute (H.subtype x) (f.range.subtype y) := by
    rintro ⟨x, hx⟩ ⟨y, τ, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (hc τ).zpow_left k
  let φ := H.subtype.noncommCoprod f.range.subtype comm
  let s := (1 : Γ →* H).prod f.rangeRestrict
  let p : H × f.range := (⟨a, Subgroup.mem_zpowers a⟩, 1)
  refine ⟨H × f.range, inferInstance, inferInstance, φ, s, p, ?_, ?_, ?_, ?_⟩
  · intro τ
    exact one_mul _
  · exact mul_one _
  · intro τ
    change (p.1 * 1, 1 * f.rangeRestrict τ) = (1 * p.1, f.rangeRestrict τ * 1)
    rw [one_mul, mul_one, one_mul, mul_one]
  · intro τ hτ
    exact MonoidHom.mem_ker.mpr (Prod.ext rfl (Subtype.ext (MonoidHom.mem_ker.mp hτ)))

private theorem finiteStar [CharZero F] (d : GaloisPinningData F (AlgebraicClosure F) G) :
    Finite (pinningStar d).range ∧
    ∃ H : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      IsOpen (H : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) ∧ H ≤ (pinningStar d).ker := by
  obtain ⟨K, hK, h⟩ := starActionContinuity F (AlgebraicClosure F) G d
  have hle : K.fixingSubgroup ≤ (pinningStar d).ker := by
    intro τ hτ
    exact (h τ fun x hx => (IntermediateField.mem_fixingSubgroup_iff K τ).mp hτ x hx).2
  have : K.fixingSubgroup.FiniteIndex := by
    constructor
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have : (pinningStar d).ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact ⟨Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (pinningStar d)).toEquiv,
    K.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen K, hle⟩

section Blocks

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base) (s : W →* Q) (p : Q)
  (hc : ∀ w, Commute p (s w))

include hc in
omit [TopologicalSpace W] in
private theorem normalize (x : ComplexGL (bigN D (Q := Q)) × W)
    (hx : x ∈ (lgroup D φ s).group) :
    (blockShift D p, (1 : W)) * x * (blockShift D p, (1 : W))⁻¹ ∈ (lgroup D φ s).group := by
  obtain ⟨g,w⟩ := x
  obtain ⟨y, hy⟩ := (mem_lgroupCarrier D φ s g w).mp hx
  change (blockShift D p * g * (blockShift D p)⁻¹, 1 * w * 1⁻¹) ∈ lgroupCarrier D φ s
  rw [one_mul, inv_one, mul_one, mem_lgroupCarrier]
  refine ⟨dualPointAction D (φ p) y, ?_⟩
  rw [← blockShift_conj, hy]
  simp only [mul_assoc]
  exact congrArg (fun a => blockShift D p * (g * a))
    (((hc w).map (blockShift D)).inv_left.inv_right.symm.eq)

/-- The block shift of the additional factor normalizes the whole L-group. -/
private def twisted (hc : ∀ w, Commute p (s w)) : Data.TwistedMatrixLGroup W where
  toMatrixLGroup := lgroup D φ s
  twist := blockShift D p
  twist_conj := normalize D φ s p hc
  twist_conj_inv x hx := by
    have h := normalize D φ s p⁻¹ (fun w => (hc w).inv_left) x hx
    rw [map_inv, ← show (blockShift D p, (1 : W))⁻¹ = ((blockShift D p)⁻¹, 1) by
      simp only [Prod.inv_mk, inv_one], inv_inv] at h
    exact h

end Blocks

set_option maxHeartbeats 900000 in
private theorem realize [IsTopologicalGroup W] {θ : G ≅ G}
    {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
    (φ : Q →* basedAutomorphisms (pinningDatum d).datum (pinningDatum d).base)
    (s : W →* Q) (p : Q)
    (hs : ∀ w, φ (s w) = pinningStar d (ρ w))
    (hp : φ p = (pinnedTwist d θ)⁻¹) (hc : ∀ w, Commute p (s w))
    (ho : ∃ H : Subgroup W, IsOpen (H : Set W) ∧ H ≤ s.ker) :
    ∃ C : MatrixChart d ρ θ,
      IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧ C.L.toMatrixLGroup.Algebraic ∧
      (∀ N : Subgroup C.L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) := by
  let D := pinningDatum d
  have cont : Continuous ((blockShift D).comp s) := by
    obtain ⟨H, hH, hle⟩ := ho
    apply continuous_of_le_ker _ H hH
    intro w hw
    change blockShift D (s w) = 1
    rw [MonoidHom.mem_ker.mp (hle hw), map_one]
  let C : MatrixChart d ρ θ := {
    L := twisted D φ s p hc
    R := bigRep D φ
    closed := isClosedSubgroup_bigRep D φ
    faithful := rep_injective D φ
    σ := (blockShift D).comp s
    continuous := cont
    mem := mem_lgroupCarrier D φ s
    weil := by
      intro w x
      have h := blockShift_conj D φ (s w) x
      rw [hs] at h
      exact h
    twist := by
      intro x
      have h := blockShift_conj D φ p x
      rw [hp] at h
      exact h
    commute := fun w => (hc w).map (blockShift D)
    finite := by
      obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite p).exists_pow_eq_one
      refine ⟨n, hn, ?_⟩
      change blockShift D p ^ n = 1
      rw [← map_pow, he, map_one] }
  exact ⟨C, lgroup_closed D φ s ho, lgroup_algebraic D φ s, lgroup_reductive D φ s⟩

end MatrixRealization

open MatrixRealization in
theorem matrixTriplet : MatrixTripletStatement := by
  classical
  intro F _ _ G _ _ d W _ _ _ ρ T
  obtain ⟨hf, H, hH, hle⟩ := finiteStar d
  have ha : IsOfFinOrder (pinnedTwist d T.θ)⁻¹ := by
    obtain ⟨n, hn, he⟩ := T.finite
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, he, inv_one]⟩
  obtain ⟨Q, hQ, hfin, φ, s, p, hs, hp, hc, hk⟩ :=
    extend (pinningStar d) _ ha (fun τ => (pinnedTwist.star d T.θ τ).inv_left)
  let : Fintype Q := Fintype.ofFinite Q
  have ho : ∃ U : Subgroup W, IsOpen (U : Set W) ∧ U ≤ (s.comp ρ.toMonoidHom).ker :=
    ⟨H.comap ρ.toMonoidHom, hH.preimage ρ.continuous, fun _ h => hk (hle h)⟩
  obtain ⟨C, hclosed, halg, hred⟩ :=
    realize (d := d) (ρ := ρ) (θ := T.θ) φ (s.comp ρ.toMonoidHom) p
      (fun w => hs (ρ w)) hp (fun w => hc (ρ w)) ho
  exact ⟨C, hclosed, halg, hred, C.dual_eq, C.equiv, fun _ => rfl⟩

end Langlands.Endoscopy.MW
