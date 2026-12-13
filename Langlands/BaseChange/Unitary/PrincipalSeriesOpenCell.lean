import Langlands.BaseChange.Unitary.PrincipalSeriesCellWeight
import Langlands.BaseChange.Unitary.PrincipalSeriesCutDetection

/-! # Quotient detection on the open Bruhat cell -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl
open scoped NNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {B : BorelData G}
  (χ : B.UnramifiedCharacter) (hB : B.IsIwasawa)

/-- Local factorization at the inverse representative through integral elements of the radical. -/
def HasCellNeighborhood (B : BorelData G) (x : G) : Prop :=
  ∃ L : OpenSubgroup G, ∀ k ∈ L, ∃ p ∈ B.borel.P, ∃ u ∈ B.borel.U,
    u ∈ B.level.subgroup ∧ x⁻¹ * k = p * (x⁻¹ * u)

/-- The torus can move a compact subset of the radical into any open subgroup. -/
def ContractsRadical (B : BorelData G) : Prop :=
  ∀ C : Set G, IsCompact C → C ⊆ B.borel.U → ∀ J : OpenSubgroup G,
    ∃ t : B.borel.M, ∀ u ∈ C, t.val * u * t.val⁻¹ ∈ J

variable {x : normalizer B.borel.M}

include hB in
theorem HasCellNeighborhood.exists_section (ho : B.HasCellNeighborhood x)
    (hx : x.val ∈ B.level.subgroup) :
    ∃ f : B.principalSeries χ, B.eval χ f x.val⁻¹ = 1 ∧
      ∀ y, B.eval χ f y ≠ 0 → ∃ p ∈ B.borel.P, ∃ u ∈ B.borel.U, u ∈ B.level.subgroup ∧
        y = p * (x.val⁻¹ * u) ∧ B.eval χ f (x.val⁻¹ * u) = 1 := by
  obtain ⟨L,hL⟩ := ho
  let f := B.bruhatCut χ x L (hB.sphericalVector χ)
  have he (y : G) (hy : y ∈ B.level.subgroup)
      (hd : DoubleCoset.mk B.borel.P L.toSubgroup x.val⁻¹ = DoubleCoset.mk B.borel.P L.toSubgroup y) :
      B.eval χ f y = 1 := by
    unfold f
    rw [eval_bruhatCut, ite_eq_left hd]
    simpa only [OneMemClass.coe_one, one_mul, map_one, Units.val_one] using
      hB.eval_sphericalVector_mul_borel χ 1 hy
  refine ⟨f, he _ (inv_mem hx) rfl, fun y hy => ?_⟩
  unfold f at hy
  rw [eval_bruhatCut] at hy
  split at hy
  · rename_i h
    obtain ⟨p,hp,k,hk,rfl⟩ := DoubleCoset.eq.mp h
    obtain ⟨q,hq,u,hu,hKu,heq⟩ := hL _ hk
    refine ⟨p*q,mul_mem hp hq,u,hu,hKu,by rw [mul_assoc, heq, mul_assoc],
      he _ (mul_mem (inv_mem hx) hKu) (DoubleCoset.eq.mpr ?_)⟩
    exact ⟨q⁻¹, inv_mem hq,k,hk, by rw [mul_assoc, heq, inv_mul_cancel_left]⟩
  · exact (hy rfl).elim

include hB in
theorem HasCellNeighborhood.exists_contracting_section (ho : B.HasCellNeighborhood x)
    (hx : x.val ∈ B.level.subgroup) (hc : B.ContractsRadical) :
    ∃ f : B.principalSeries χ, SupportedOnCell χ x f ∧ ContractsToCuts χ f := by
  obtain ⟨f,hf,hs⟩ := ho.exists_section χ hB hx
  refine ⟨f, fun y hy => ?_, fun J hJ H hH => ?_⟩
  · obtain ⟨p,hp,u,hu,_,rfl,_⟩ := hs _ hy
    refine ⟨⟨u,B.borel.U_le_P hu⟩, (Induction.quotientMap_eq_iff _ _ _).mpr ?_⟩
    change p * (x.val⁻¹ * u) * (x.val⁻¹ * u)⁻¹ ∈ B.borel.P
    rwa [mul_inv_cancel_right]
  let C := ((B.level.subgroup : Set G) ∩ B.borel.U) ∪ (Subtype.val '' (H : Set B.borel.U))
  have hC : IsCompact C := (B.level.isCompact.inter_right B.borel.closed_U).union
    (hH.image continuous_subtype_val)
  have hU : C ⊆ B.borel.U := by
    rintro u (hu | ⟨v,_,rfl⟩)
    · exact hu.2
    · exact v.2
  let J' := J.comap (MulAut.conj x.val⁻¹).toMonoidHom (by
    change Continuous (fun z : G => x.val⁻¹ * z * (x.val⁻¹)⁻¹)
    fun_prop)
  obtain ⟨t,ht⟩ := hc C hC hU J'
  let g := x.val⁻¹ * t.val
  let m : B.borel.P := ⟨_,B.borel.M_le_P (B.leviConj x t).property⟩
  have hm : g = m.val * x.val⁻¹ := by
    change _ = x.val⁻¹ * t.val * x.val * x.val⁻¹
    rw [mul_inv_cancel_right]
  have hg (u : G) (hu : u ∈ C) : g * u * g⁻¹ ∈ J := by
    have h := ht u hu
    change x.val⁻¹ * (t.val * u * t.val⁻¹) * (x.val⁻¹)⁻¹ ∈ J at h
    convert h using 1
    unfold g
    group
  let b := sphericalCharacter χ (B.borel.projection m)
  let v := (b : ℂ)⁻¹ • (B.principalSeries χ).representation g f
  have hv (u : G) (hu : B.eval χ f (x.val⁻¹ * u) = 1) : B.eval χ v (g * u * g⁻¹) = 1 := by
    change (b : ℂ)⁻¹ * B.eval χ f (g * u * g⁻¹ * g) = 1
    rw [inv_mul_cancel_right, hm, mul_assoc, eval_borel_mul, hu, mul_one]
    exact inv_mul_cancel₀ (Units.ne_zero b)
  have hsupport (y : G) (hy : B.eval χ v y ≠ 0) :
      ∃ p : B.borel.P, ∃ k ∈ J, y = p.val * k ∧ B.eval χ v k = 1 := by
    have hn : B.eval χ f (y * g) ≠ 0 := by
      intro hz
      apply hy
      change (b : ℂ)⁻¹ * B.eval χ f (y * g) = 0
      rw [hz,mul_zero]
    obtain ⟨p,hp,u,hu,hKu,he,hfu⟩ := hs _ hn
    refine ⟨⟨p,hp⟩ * m⁻¹,_,hg u (Or.inl ⟨hKu,hu⟩),?_,hv _ hfu⟩
    change y = p * m.val⁻¹ * (g * u * g⁻¹)
    rw [show y = p * (x.val⁻¹ * u) * g⁻¹ by rw [← he,mul_inv_cancel_right],hm]
    group
  refine ⟨g,(b : ℂ)⁻¹, fun u => hg _ (Or.inr ⟨u.val,u.property,rfl⟩),?_,?_,?_⟩
  · change 0 < (B.eval χ v 1).re
    have h := hv 1 (by rwa [mul_one])
    rw [mul_one,mul_inv_cancel] at h
    simp [h]
  · intro y hy
    change 0 ≤ (B.eval χ v y).re
    by_cases hn : B.eval χ v y = 0
    · simp [hn]
    obtain ⟨p,k,hk,he,hv'⟩ := hsupport _ hn
    have hp : p.val ∈ B.level.subgroup := by
      rw [show p.val = y * k⁻¹ by rw [he,mul_inv_cancel_right]]
      exact mul_mem (hJ hy) (inv_mem (hJ hk))
    rw [he,eval_borel_mul,hv',sphericalCharacter_eq_one _ (hB.projection_mem _ hp)]
    simp
  · intro y hy
    obtain ⟨p,k,hk,he,_⟩ := hsupport _ hy
    exact ⟨_,p.property,k,hk,he⟩

include hB in
theorem detectsQuotients_of_openCell [T2Space G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite B.W]
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection)
    (rep : B.W → normalizer B.borel.M) (hrep : ∀ w, (QuotientGroup.mk (rep w) : B.W) = w)
    (hbij : Function.Bijective fun w =>
      DoubleCoset.mk B.borel.P B.borel.P ((rep w : G))⁻¹)
    (hx : ∀ w, ∀ h ∈ B.borel.U, ((rep w : G))⁻¹ * h * rep w ∈ B.borel.P →
      ((rep w : G))⁻¹ * h * rep w ∈ B.borel.U)
    (hmod : ∀ w l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj (rep w) l) =
      (B.cellModulus (rep w) l : ℝ≥0) ^ 2)
    (w : B.W) (hw : (rep w).val ∈ B.level.subgroup)
    (ho : B.HasCellNeighborhood (rep w)) (hc : B.ContractsRadical) :
    B.DetectsQuotients (B.principalSeries χ) (B.jacquetWeight χ w) := by
  obtain ⟨f,hs,hf⟩ := ho.exists_contracting_section χ hB hw hc
  exact hf.detectsQuotients hB hlim _ (SupportedOnCell.weight hlim hproj rep hrep hbij hx hmod w hs)

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
