import Langlands.BaseChange.Unitary.SimilitudePointChart

/-! # Power maps near the identity and on fixed subgroups -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.GroupScheme Langlands.Global.LocalModularCharacter
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- The power map is injective and open on a neighbourhood of one. -/
def SimilitudePowerOpen (Y : Type) [Group Y] [TopologicalSpace Y] (d : ℕ) : Prop :=
  ∃ U : Set Y, IsOpen U ∧ 1 ∈ U ∧ Set.InjOn (fun x => x ^ d) U ∧
    ∀ V ⊆ U, IsOpen V → IsOpen ((fun x => x ^ d) '' V)

section Group

variable {Y Z : Type} [Group Y] [Group Z] [TopologicalSpace Y] [TopologicalSpace Z] {d : ℕ}

theorem SimilitudePowerOpen.of_equiv (e : Y ≃ₜ* Z) (h : SimilitudePowerOpen Z d) :
    SimilitudePowerOpen Y d := by
  obtain ⟨U, ho, hm, hi, hu⟩ := h
  refine ⟨e ⁻¹' U, ho.preimage e.continuous, by simpa using hm, ?_, ?_⟩
  · intro a ha b hb hab
    exact e.injective (hi ha hb (by simpa only [map_pow] using congrArg e hab))
  · intro V hv hv'
    have he : (fun x => x ^ d) '' V = e ⁻¹' ((fun x => x ^ d) '' (e '' V)) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, (map_pow e a d).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ha, e.injective ((map_pow e a d).trans h)⟩
    rw [he]
    exact (hu _ (Set.image_subset_iff.mpr hv) (e.toHomeomorph.isOpenMap _ hv')).preimage e.continuous

/-- A sufficiently small root of a fixed point is fixed by uniqueness. -/
theorem SimilitudePowerOpen.fixed (h : SimilitudePowerOpen Y d) (f : Y →* Y)
    (hf : Continuous f) (S : Subgroup Y) (hs : ∀ x, x ∈ S ↔ f x = x) :
    SimilitudePowerOpen S d := by
  obtain ⟨U, ho, hm, hi, hu⟩ := h
  let W := U ∩ f ⁻¹' U
  have hw : IsOpen W := ho.inter (ho.preimage hf)
  refine ⟨Subtype.val ⁻¹' W, hw.preimage continuous_subtype_val, ⟨hm, ?_⟩, ?_, ?_⟩
  · change f 1 ∈ U
    rwa [map_one]
  · intro a ha b hb hab
    exact Subtype.ext (hi ha.1 hb.1 (congrArg Subtype.val hab))
  · intro V hv hv'
    obtain ⟨B, hb, rfl⟩ := isOpen_induced_iff.mp hv'
    have he : (fun x : S => x ^ d) '' (Subtype.val ⁻¹' B) =
        Subtype.val ⁻¹' ((fun x => x ^ d) '' (B ∩ W)) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.val, ⟨ha, hv ha⟩, rfl⟩
      · rintro ⟨a, ⟨ha, ha₁, ha₂⟩, he⟩
        have hfa : f a = a := hi ha₂ ha₁ (by
          change f a ^ d = a ^ d
          change a ^ d = y.val at he
          rw [← map_pow, he, (hs _).mp y.property])
        exact ⟨⟨a, (hs _).mpr hfa⟩, ha, Subtype.ext he⟩
    rw [he]
    exact (hu _ (fun _ hx => hx.2.1) (hb.inter hw)).preimage continuous_subtype_val

end Group

variable {K : Type} [NontriviallyNormedField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]

local notation "P" => CommAlgCat.of K K
local notation "X" => G.affinePoints P
local notation "E" d:max => (Fin d → K)

local instance powerCoeffTopology : TopologicalSpace P := inferInstanceAs (TopologicalSpace K)
local instance powerCoeffRing : IsTopologicalRing P := inferInstanceAs (IsTopologicalRing K)
local instance powerPointsTopology : TopologicalSpace X := G.affinePointsTopologicalSpace P
local instance powerPointsGroup : IsTopologicalGroup X := G.affinePointsIsTopologicalGroup P

attribute [local instance] chartLieKernelCommGroup chartLieKernelModule

private theorem power_family (A : SimilitudePointChart G) (d : ℕ) :
    ∃ hf : IsRegularFamily G (strictDiffSubalgebra K K 0) (fun t => A.φ.symm t ^ d),
      ∀ v, familyTangent G 0 v _ hf = (familyTangent G 0 v A.φ.symm A.reg) ^ d := by
  induction d with
  | zero =>
    simp only [pow_zero]
    refine ⟨isRegularFamily_const (const_mem_strictDiffSubalgebra _) 1, fun v => ?_⟩
    rw [familyTangent_const, map_one]
  | succ d ih =>
    obtain ⟨hf, he⟩ := ih
    simp only [pow_succ]
    exact ⟨hf.mul A.reg, fun v => (familyTangent_mul G 0 v hf A.reg).trans
      (congrArg (· * _) (he v))⟩

set_option maxHeartbeats 600000 in
/-- In characteristic zero the derivative of a positive power at one is invertible. -/
theorem similitudePowerOpen_of_smooth [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [CompleteSpace K] [CharZero K] (hG : Smooth G.X.hom) (d : ℕ) (hd : 0 < d) :
    SimilitudePowerOpen X d := by
  obtain ⟨A⟩ := nonempty_similitudePointChart G hG
  obtain ⟨hf, ht⟩ := power_family G A d
  let f (z : E A.d) := A.φ.symm z ^ d
  have h : f 0 = 1 := by simp [f, A.symm_zero]
  obtain ⟨L, hL, he⟩ := A.deriv hf h (A.cont.pow d)
  have hs : Function.Surjective L := by
    intro w
    let y := pointedTangent G A.reg A.symm_zero w
    let x := ((d : K)⁻¹ • Additive.ofMul y).toMul
    have hx : x ^ d = y := by
      apply Additive.ofMul.injective
      rw [ofMul_pow, ← Nat.cast_smul_eq_nsmul K]
      exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hd.ne') _
    refine ⟨A.κ x, (he _).trans ((congrArg A.κ (Subtype.ext ?_)).trans (A.coord w))⟩
    change familyTangent G 0 (A.κ x) _ hf = y.val
    rw [ht, A.realizes]
    exact congrArg Subtype.val hx
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩).toContinuousLinearEquiv
  have hd' : HasStrictFDerivAt (fun z => A.φ (f z)) (e : (E A.d) →L[K] (E A.d)) 0 := hL
  let ψ := hd'.toOpenPartialHomeomorph _
  let Φ := (A.φ.trans ψ).trans A.φ.symm
  have hΦ : (1 : X) ∈ Φ.source := by
    refine ⟨⟨A.one, ?_⟩, ?_⟩
    · change A.φ 1 ∈ ψ.source
      rw [A.zero]
      exact hd'.mem_toOpenPartialHomeomorph_source
    · change A.φ (f (A.φ 1)) ∈ A.φ.target
      rw [A.zero, h]
      exact A.φ.map_source A.one
  let U := Φ.source ∩ (fun x => x ^ d) ⁻¹' A.φ.source
  have heq : Set.EqOn (fun x => x ^ d) Φ U := by
    intro x hx
    change x ^ d = A.φ.symm (A.φ (A.φ.symm (A.φ x) ^ d))
    rw [A.φ.left_inv hx.1.1.1, A.φ.left_inv hx.2]
  refine ⟨U, Φ.open_source.inter (A.φ.open_source.preimage (continuous_id.pow d)),
    ⟨hΦ, by simpa using A.one⟩, ?_, ?_⟩
  · exact (Φ.injOn.mono Set.inter_subset_left).congr heq.symm
  · intro V hv ho
    rw [(heq.mono hv).image_eq]
    exact Φ.isOpen_image_of_subset_source ho (hv.trans Set.inter_subset_left)

end Langlands.BaseChange.Unitary
