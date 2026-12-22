import Langlands.Representation.RealReductive.CayleyPartialLeviRoots

/-! # Parity of a second real coroot under Levi restriction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists
universe u v
set_option maxHeartbeats 2400000

private theorem ncard_flip {ι : Type*} (S : Set ι) (hs : S.Finite) (f : ι → ℝ)
    (g : ι → ι) (hg : Function.Involutive g) (hm : Set.MapsTo g S S)
    (hf : ∀ i ∈ S, f (g i) = -f i) (hn : ∀ i ∈ S, f i ≠ 0) :
    S.ncard = 2 * {i ∈ S | 0 < f i}.ncard := by
  let P := {i ∈ S | 0 < f i}
  let N := {i ∈ S | f i < 0}
  have hd : Disjoint P N := Set.disjoint_left.mpr fun _ hp hn => hp.2.not_ge hn.2.le
  have hu : P ∪ N = S := by
    refine Set.Subset.antisymm (fun _ h => h.elim And.left And.left) fun i hi => ?_
    rcases lt_or_gt_of_ne (hn i hi) with hi'|hi'
    · exact Or.inr ⟨hi,hi'⟩
    · exact Or.inl ⟨hi,hi'⟩
  have he : N.ncard = P.ncard := by
    refine Set.BijOn.ncard_eq (f := g) ⟨fun i hi => ⟨hm hi.1,?_⟩,hg.injective.injOn,?_⟩
    · rw [hf i hi.1]; exact neg_pos.mpr hi.2
    · intro i hi
      refine ⟨g i,⟨hm hi.1,?_⟩,hg i⟩
      rw [hf i hi.1]; exact neg_neg_of_pos hi.2
  exact (congrArg Set.ncard hu).symm.trans
    ((Set.ncard_union_eq hd (hs.sep _) (hs.sep _)).trans (by rw [he,two_mul]))

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α β : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)

/-- Reflection on the real Cartan in the coroot of a normalized triple. -/
def realCartanReflection : h →ₗ[ℝ] h :=
  LinearMap.id - (Complex.reLm.comp α).smulRight C.coroot

theorem realCartanReflection_apply (Y : h) :
    C.realCartanReflection Y = Y - (α Y).re • C.coroot := rfl

theorem realCartanReflection_coroot : C.realCartanReflection C.coroot = -C.coroot := by
  rw [realCartanReflection_apply, C.coroot_value, two_smul]
  abel

theorem realCartanReflection_fixed {Y : h} (hy : (α Y).re = 0) : C.realCartanReflection Y = Y := by
  rw [realCartanReflection_apply,hy,zero_smul,sub_zero]

theorem realCartanReflection_involutive : Function.Involutive C.realCartanReflection := by
  intro Y
  rw [realCartanReflection_apply C Y, map_sub, map_smul, realCartanReflection_coroot,
    realCartanReflection_apply C Y, smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- The normalized reflection acts on the ambient Cartan roots. -/
theorem isCartanRoot_realCartanReflection {γ : h →ₗ[ℝ] ℂ} (hg : R.IsCartanRoot h γ) :
    R.IsCartanRoot h (γ.comp C.realCartanReflection) := by
  have had (Y : h) : R.adjoint C.reflectionRepresentative (C.realCartanReflection Y) =
      (Y : R.lieAlgebra) := by
    exact (C.adjoint_reflectionRepresentative (C.realCartanReflection Y)).trans
      (congrArg Subtype.val (C.realCartanReflection_involutive Y))
  refine ⟨fun hz => hg.1 ?_,?_⟩
  · ext Y
    have he := LinearMap.congr_fun hz (C.realCartanReflection Y)
    rwa [LinearMap.comp_apply, C.realCartanReflection_involutive Y, LinearMap.zero_apply] at he
  obtain ⟨V,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg.2
  refine (Submodule.ne_bot_iff _).mpr ⟨R.complexAdjoint C.reflectionRepresentative V,?_,
    fun he => hv0 ((R.complexAdjoint C.reflectionRepresentative).injective (he.trans (map_zero _).symm))⟩
  apply (R.mem_cartanRootSpace h).mpr
  intro Y
  have hY : (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) = R.complexAdjoint C.reflectionRepresentative
      ((1 : ℂ) ⊗ₜ[ℝ] (C.realCartanReflection Y : R.lieAlgebra)) := by
    rw [complexAdjoint_tmul, had]
  rw [hY, ← LieEquiv.map_lie, (R.mem_cartanRootSpace h).mp hv, map_smul, LinearMap.comp_apply]

private theorem inv_exp_neg (z : ℂ) (he : Complex.exp ((Real.pi * Complex.I) * z) = -1) :
    Complex.exp ((Real.pi * Complex.I) * -z) = -1 := by
  rw [mul_neg, Complex.exp_neg, he]
  simp

variable (hh : R.IsThetaStableCartan h) (B : R.RealCartanRootTriple h β)
  (hCB : (α B.coroot).re = 0) (hBC : (β C.coroot).re = 0)
  (X : h) (hx : (X : R.lieAlgebra) ∈ R.realKAlgebra)
  (hmix : ∀ γ ∈ C.negativeCorootRoots, γ B.coroot ≠ 0 → γ X ≠ 0)

private theorem coroot_nonzero_re (hh : R.IsThetaStableCartan h) {γ : h →ₗ[ℝ] ℂ}
    (hg : R.IsCartanRoot h γ) (hn : γ C.coroot ≠ 0) : (γ C.coroot).re ≠ 0 := by
  intro he
  exact hn (Complex.ext he (cartanRoot_im_eq_zero_of_mem_pSpace hh hg C.coroot
    (R.mem_pSpace.mpr (congrArg Subtype.val C.daggerLie_coroot))))

include hh hCB hBC hx hmix in
/-- The roots discarded from the count for `C` by restricting along `B`
occur in a multiple of eight. -/
theorem eight_dvd_negativeCorootRoots_off_line
    (ha : R.IsCartanRoot h α) (hb : R.IsCartanRoot h β) :
    8 ∣ {γ ∈ C.negativeCorootRoots | γ B.coroot ≠ 0}.ncard := by
  let S := {γ ∈ C.negativeCorootRoots | γ B.coroot ≠ 0}
  let U := {γ ∈ S | 0 < (γ X).im}
  let V := {γ ∈ U | 0 < (γ B.coroot).re}
  have hs : S.Finite := (finite_cartanRoots hh.1).subset fun _ he => he.1.1
  have hu : U.Finite := hs.sep _
  have hv : V.Finite := hu.sep _
  have h1 : S.ncard = 2 * U.ncard := by
    refine ncard_flip S hs (fun γ => (γ X).im) Neg.neg neg_neg ?_ (fun _ _ => Complex.neg_im _) ?_
    · rintro γ ⟨⟨hg,he⟩,hn⟩
      exact ⟨⟨isCartanRoot_neg hh hg,inv_exp_neg _ he⟩,neg_ne_zero.mpr hn⟩
    · intro γ hg hz
      exact hmix γ hg.1 hg.2 (Complex.ext (cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hg.1.1 X hx) hz)
  have hinv (D : h →ₗ[ℝ] h) (hd : Function.Involutive D) :
      Function.Involutive (fun γ : h →ₗ[ℝ] ℂ => γ.comp D) := by
    intro γ
    ext Z
    exact congrArg γ (hd Z)
  have h2 : U.ncard = 2 * V.ncard := by
    refine ncard_flip U hu (fun γ => (γ B.coroot).re) (fun γ => γ.comp B.realCartanReflection)
      (hinv _ B.realCartanReflection_involutive) ?_ ?_ (fun γ hg => B.coroot_nonzero_re hh hg.1.1.1 hg.1.2)
    · rintro γ ⟨⟨⟨hg,he⟩,hn⟩,hp⟩
      refine ⟨⟨⟨B.isCartanRoot_realCartanReflection hg,?_⟩,?_⟩,?_⟩
      · rw [LinearMap.comp_apply, B.realCartanReflection_fixed hBC]; exact he
      · rw [LinearMap.comp_apply, B.realCartanReflection_coroot, map_neg]; exact neg_ne_zero.mpr hn
      · rw [LinearMap.comp_apply, B.realCartanReflection_fixed
          (cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hb X hx)]; exact hp
    · intro γ _
      rw [LinearMap.comp_apply,B.realCartanReflection_coroot,map_neg,Complex.neg_re]
  have h3 : V.ncard = 2 * {γ ∈ V | 0 < (γ C.coroot).re}.ncard := by
    refine ncard_flip V hv (fun γ => (γ C.coroot).re) (fun γ => γ.comp C.realCartanReflection)
      (hinv _ C.realCartanReflection_involutive) ?_ ?_ ?_
    · rintro γ ⟨⟨⟨⟨hg,he⟩,hn⟩,hp⟩,hq⟩
      refine ⟨⟨⟨⟨C.isCartanRoot_realCartanReflection hg,?_⟩,?_⟩,?_⟩,?_⟩
      · rw [LinearMap.comp_apply,C.realCartanReflection_coroot,map_neg]; exact inv_exp_neg _ he
      · rw [LinearMap.comp_apply,C.realCartanReflection_fixed hCB]; exact hn
      · rw [LinearMap.comp_apply, C.realCartanReflection_fixed
          (cartanRoot_re_eq_zero_of_mem_realKAlgebra hh ha X hx)]; exact hp
      · rw [LinearMap.comp_apply,C.realCartanReflection_fixed hCB]; exact hq
    · intro γ _
      rw [LinearMap.comp_apply,C.realCartanReflection_coroot,map_neg,Complex.neg_re]
    · intro γ hg
      apply C.coroot_nonzero_re hh hg.1.1.1.1
      intro he
      have hf := hg.1.1.1.2
      rw [he, mul_zero, Complex.exp_zero] at hf
      norm_num at hf
  refine ⟨{γ ∈ V | 0 < (γ C.coroot).re}.ncard, ?_⟩
  change S.ncard = _
  rw [h1,h2,h3]
  ring

include hh hCB hBC hx hmix in
/-- Restriction along a different real coroot preserves the parity scalar
provided the discarded roots do not vanish at the compact vector. -/
theorem corootParitySign_partialLeviTriple (ha : R.IsCartanRoot h α) (hb : R.IsCartanRoot h β)
    (Q : ParabolicPair R) (hle : Q.splitPart ≤ (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hQ : Q.splitPart = Submodule.span ℝ ({((B.coroot : R.lieAlgebra) : A)} : Set A))
    (hz : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (α Z).re = 0) :
    (C.partialLeviTriple hh Q hle hz).corootParitySign = C.corootParitySign := by
  let S := {γ ∈ C.negativeCorootRoots | ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → γ Z = 0}
  let U := {γ ∈ C.negativeCorootRoots | γ B.coroot ≠ 0}
  have hB : ((B.coroot : R.lieAlgebra) : A) ∈ Q.splitPart := by
    rw [hQ]; exact Submodule.subset_span (Set.mem_singleton _)
  have hf : C.negativeCorootRoots.Finite := (finite_cartanRoots hh.1).subset fun _ hg => hg.1
  have hd : Disjoint S U := Set.disjoint_left.mpr fun _ hs hu => hu.2 (hs.2 _ hB)
  have he : S ∪ U = C.negativeCorootRoots := by
    refine Set.Subset.antisymm (fun _ h => h.elim And.left And.left) fun γ hg => ?_
    by_cases hn : γ B.coroot = 0
    · refine Or.inl ⟨hg,fun Z hZ => ?_⟩
      rw [hQ, Submodule.mem_span_singleton] at hZ
      obtain ⟨r,hr⟩ := hZ
      rw [← show r • B.coroot = Z from Subtype.ext (Subtype.ext hr),map_smul,hn,smul_zero]
    · exact Or.inr ⟨hg,hn⟩
  obtain ⟨k,hk⟩ := C.eight_dvd_negativeCorootRoots_off_line hh B hCB hBC X hx hmix ha hb
  have hn : C.negativeCorootRoots.ncard = S.ncard + 8 * k :=
    (congrArg Set.ncard he).symm.trans ((Set.ncard_union_eq hd (hf.sep _) (hf.sep _)).trans
      (congrArg (S.ncard + ·) hk))
  have he' : C.negativeCorootRoots.ncard / 4 = S.ncard / 4 + 2 * k := by omega
  unfold corootParitySign
  rw [Q.ncard_negativeCorootRoots_partialLevi hh hle C hz, he', pow_add, pow_mul]
  norm_num [S]

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
