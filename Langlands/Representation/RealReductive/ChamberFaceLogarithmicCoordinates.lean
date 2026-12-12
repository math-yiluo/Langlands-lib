import Langlands.Analysis.HolomorphicSystemDescent
import Langlands.Representation.RealReductive.ChamberFaceOverlap

/-! # Product coordinates for a face tube -/

noncomputable section

set_option autoImplicit false

open Metric Set
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u}

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => I ⊕ Δ
local notation "Params[" S "]" => I ⊕ (Sᶜ : Set Δ)

/-- List the central and complementary axes first and the active axes last. -/
def chamberFaceLogarithmicIndex (S : Set Δ) : (Params[S] ⊕ S) ≃ Axes := by
  classical
  exact (Equiv.sumAssoc I (Sᶜ : Set Δ) S).trans
    (Equiv.sumCongr (Equiv.refl I)
      ((Equiv.sumComm (Sᶜ : Set Δ) S).trans (Equiv.Set.sumCompl S)))

@[simp]
theorem chamberFaceLogarithmicIndex_inl_inl (S : Set Δ) (i : I) :
    P.chamberFaceLogarithmicIndex S (Sum.inl (Sum.inl i)) = Sum.inl i :=
  rfl

@[simp]
theorem chamberFaceLogarithmicIndex_inl_inr (S : Set Δ) (j : (Sᶜ : Set Δ)) :
    P.chamberFaceLogarithmicIndex (I := I) S (Sum.inl (Sum.inr j)) = Sum.inr j.val :=
  rfl

@[simp]
theorem chamberFaceLogarithmicIndex_inr (S : Set Δ) (j : S) :
    P.chamberFaceLogarithmicIndex (I := I) S (Sum.inr j) = Sum.inr j.val :=
  rfl

variable [Fintype I] (S : Set P.simpleRestrictedRoots)

/-- Split logarithmic coordinates into parameters and active variables. -/
def chamberFaceLogarithmicSplit : (Axes → ℂ) ≃L[ℂ] ((Params[S] → ℂ) × (S → ℂ)) :=
  ((LinearEquiv.funCongrLeft ℂ ℂ (P.chamberFaceLogarithmicIndex S)).trans
    (LinearEquiv.sumArrowLequivProdArrow Params[S] S ℂ ℂ)).toContinuousLinearEquiv

@[simp]
theorem chamberFaceLogarithmicSplit_fst_inl (z : Axes → ℂ) (i : I) :
    (P.chamberFaceLogarithmicSplit S z).1 (Sum.inl i) = z (Sum.inl i) :=
  rfl

@[simp]
theorem chamberFaceLogarithmicSplit_fst_inr (z : Axes → ℂ) (j : (Sᶜ : Set Δ)) :
    (P.chamberFaceLogarithmicSplit S z).1 (Sum.inr j) = z (Sum.inr j.val) :=
  rfl

@[simp]
theorem chamberFaceLogarithmicSplit_snd (z : Axes → ℂ) (j : S) :
    (P.chamberFaceLogarithmicSplit S z).2 j = z (Sum.inr j.val) :=
  rfl

@[simp]
theorem chamberFaceLogarithmicSplit_symm_inl
    (p : (Params[S] → ℂ) × (S → ℂ)) (i : I) :
    (P.chamberFaceLogarithmicSplit S).symm p (Sum.inl i) = p.1 (Sum.inl i) := by
  have h := (P.chamberFaceLogarithmicSplit S).apply_symm_apply p
  exact congrArg (fun q => q.1 (Sum.inl i)) h

@[simp]
theorem chamberFaceLogarithmicSplit_symm_inr_compl
    (p : (Params[S] → ℂ) × (S → ℂ)) (j : (Sᶜ : Set Δ)) :
    (P.chamberFaceLogarithmicSplit S).symm p (Sum.inr j.val) = p.1 (Sum.inr j) := by
  have h := (P.chamberFaceLogarithmicSplit S).apply_symm_apply p
  exact congrArg (fun q => q.1 (Sum.inr j)) h

@[simp]
theorem chamberFaceLogarithmicSplit_symm_inr_active
    (p : (Params[S] → ℂ) × (S → ℂ)) (j : S) :
    (P.chamberFaceLogarithmicSplit S).symm p (Sum.inr j.val) = p.2 j := by
  have h := (P.chamberFaceLogarithmicSplit S).apply_symm_apply p
  exact congrArg (fun q => q.2 j) h

/-- The parameter domain for the face tube. The central axes are unrestricted.
Each complementary coordinate is in the disk about its real base coordinate
and in the half-plane with real part less than one. -/
def chamberFaceParameterDomain (a : Axes → ℝ) (δ : ℝ) : Set (Params[S] → ℂ) :=
  {x | ∀ j : (Sᶜ : Set Δ), x (Sum.inr j) ∈
    {t : ℂ | t.re < 1} ∩ ball (a (Sum.inr j.val) : ℂ) δ}

omit [Fintype I] in
private theorem chamberFaceParameterDomain_eq_iInter (a : Axes → ℝ) (δ : ℝ) :
    P.chamberFaceParameterDomain S a δ = ⋂ j : (Sᶜ : Set Δ),
      (fun x : Params[S] → ℂ => x (Sum.inr j)) ⁻¹'
        ({t : ℂ | t.re < 1} ∩ ball (a (Sum.inr j.val) : ℂ) δ) := by
  ext x
  simp only [chamberFaceParameterDomain, mem_ofPred_eq, mem_iInter, mem_preimage]

omit [Fintype I] in
theorem isOpen_chamberFaceParameterDomain (a : Axes → ℝ) (δ : ℝ) :
    IsOpen (P.chamberFaceParameterDomain S a δ) := by
  rw [P.chamberFaceParameterDomain_eq_iInter]
  exact isOpen_iInter_of_finite fun j =>
    ((isOpen_lt Complex.continuous_re continuous_const).inter isOpen_ball).preimage
      (continuous_apply (Sum.inr j))

omit [Fintype I] in
theorem convex_chamberFaceParameterDomain (a : Axes → ℝ) (δ : ℝ) :
    Convex ℝ (P.chamberFaceParameterDomain S a δ) := by
  rw [P.chamberFaceParameterDomain_eq_iInter]
  have hplane : Convex ℝ {t : ℂ | t.re < 1} :=
    (convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  refine convex_iInter fun j => ?_
  let l : (Params[S] → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj (Sum.inr j)
  exact (hplane.inter (convex_ball _ _)).linear_preimage l

/-- In the split coordinates the face tube is the product of its parameter
domain and the deep active logarithmic half-planes. -/
theorem mem_chamberFaceGermTube_iff_logarithmicSplit {a : Axes → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {z : Axes → ℂ} :
    z ∈ P.chamberFaceGermTube S a δ ↔ P.chamberFaceLogarithmicSplit S z ∈
      P.chamberFaceParameterDomain S a δ ×ˢ logarithmicDomain (fun _ : S => -P.chamberFaceDepth) := by
  change ((∀ j ∈ S, (z (Sum.inr j)).re < -P.chamberFaceDepth) ∧
      (∀ j ∉ S, (z (Sum.inr j)).re < 1)) ∧
      P.chamberFaceTransportBase S a z ∈ ball (realCoordinateInclusion a) δ ↔ _
  rw [mem_ball, dist_pi_lt_iff hδ]
  constructor
  · rintro ⟨⟨ha, hn⟩, hdist⟩
    refine ⟨fun j => ⟨?_, ?_⟩, fun j => ?_⟩
    · simpa only [chamberFaceLogarithmicSplit_fst_inr, mem_ofPred_eq] using hn j.val j.property
    · simpa only [chamberFaceLogarithmicSplit_fst_inr, mem_ball,
        P.chamberFaceTransportBase_apply_compl a z j.property, realCoordinateInclusion_apply]
        using hdist (Sum.inr j.val)
    · simpa only [chamberFaceLogarithmicSplit_snd] using ha j.val j.property
  · rintro ⟨hpar, hact⟩
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, fun i => ?_⟩
    · exact hact ⟨j, hj⟩
    · exact (hpar ⟨j, hj⟩).1
    · cases i with
      | inl i =>
        simpa only [P.chamberFaceTransportBase_inl, realCoordinateInclusion_apply, dist_self]
          using hδ
      | inr j =>
        by_cases hj : j ∈ S
        · simpa only [P.chamberFaceTransportBase_apply_active a z hj,
            realCoordinateInclusion_apply, dist_self] using hδ
        · simpa only [chamberFaceLogarithmicSplit_fst_inr, mem_ball,
            P.chamberFaceTransportBase_apply_compl a z hj, realCoordinateInclusion_apply]
            using (hpar ⟨j, hj⟩).2

/-- On the overlap, the complementary parameters also have strictly negative
real parts. -/
theorem mem_chamberFaceOverlap_iff_logarithmicSplit {a : Axes → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {z : Axes → ℂ} :
    z ∈ P.chamberFaceOverlap S a δ ↔
      P.chamberFaceLogarithmicSplit S z ∈
        P.chamberFaceParameterDomain S a δ ×ˢ logarithmicDomain (fun _ : S => -P.chamberFaceDepth) ∧
      ∀ j : (Sᶜ : Set Δ), ((P.chamberFaceLogarithmicSplit S z).1 (Sum.inr j)).re < 0 := by
  rw [chamberFaceOverlap, mem_inter_iff, P.mem_complexLogarithmicChamber,
    P.mem_chamberFaceGermTube_iff_logarithmicSplit S hδ]
  constructor
  · exact fun ⟨hch, hface⟩ => ⟨hface, fun j => hch j.val⟩
  · rintro ⟨hface, hpar⟩
    refine ⟨fun j => ?_, hface⟩
    by_cases hj : j ∈ S
    · have h := hface.2 ⟨j, hj⟩
      exact h.trans (neg_lt_zero.mpr P.chamberFaceDepth_pos)
    · exact hpar ⟨j, hj⟩

end Langlands.RealReductive.ParabolicPair
