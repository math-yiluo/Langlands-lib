import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Global.LeftCosetSpace

/-! # Continuous right-invariant extension across a compact factor -/

noncomputable section

open Set Topology

namespace Langlands.CompactFactorization

open Langlands.Global Langlands.QuotientIntegration

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsCompact (K : Set G))
  (hprod : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
  (f : C(H, ℂ)) (hfix : ∀ (h d : H), (d : G) ∈ K → f (h * d) = f h)

include hfix in
private theorem invariant_factorFunction (d : diagonalSubgroup H K) (p : H × K) :
    f (((d : H × K) * p).1⁻¹) = f p.1⁻¹ := by
  have hd : ((d : H × K).1 : G) = ((d : H × K).2 : G) :=
    (mem_diagonalSubgroup H K).mp d.property
  change f ((d.val.1 * p.1)⁻¹) = f p.1⁻¹
  rw [mul_inv_rev]
  apply hfix
  change (((d.val.1 : H) : G)⁻¹) ∈ K
  rw [hd]
  exact K.inv_mem d.val.2.property

/-- Extend a function on `H` to the product `H K`, taking it to be invariant
under the right compact factor. The function on `H` is invariant under `H ∩ K`. -/
def extendAcrossCompactFactor : C(G, ℂ) := by
  let E := factorHomeomorph hH hK hprod
  let F : H × K → ℂ := fun p => f p.1⁻¹
  let ψ := LeftCosetSpace.lift (diagonalSubgroup H K) F (invariant_factorFunction f hfix)
  have hf : Continuous F := f.continuous.comp continuous_fst.inv
  have hψ : Continuous ψ := (LeftCosetSpace.continuous_iff (diagonalSubgroup H K)).mpr hf
  exact ⟨ψ ∘ E.symm, hψ.comp E.symm.continuous⟩

@[simp] theorem extendAcrossCompactFactor_mul (h : H) (k : K) :
    extendAcrossCompactFactor hH hK hprod f hfix ((h : G) * k) = f h := by
  let E := factorHomeomorph hH hK hprod
  let p : H × K := (h⁻¹, k)
  let q := LeftCosetSpace.mk (diagonalSubgroup H K) p
  have hq : E q = (h : G) * k := by
    change (p.1 : G)⁻¹ * (p.2 : G) = _
    simp only [p, Subgroup.coe_inv, inv_inv]
  change LeftCosetSpace.lift _ (fun p : H × K => f p.1⁻¹)
    (invariant_factorFunction f hfix) (E.symm ((h : G) * k)) = _
  rw [← hq, Homeomorph.symm_apply_apply]
  change f ((h⁻¹)⁻¹) = f h
  rw [inv_inv]

@[simp] theorem extendAcrossCompactFactor_restrict (h : H) :
    extendAcrossCompactFactor hH hK hprod f hfix h = f h := by
  have he := extendAcrossCompactFactor_mul hH hK hprod f hfix h (1 : K)
  simpa only [OneMemClass.coe_one, mul_one] using he

/-- Right multiplication by the compact factor leaves the extended function invariant. -/
theorem extendAcrossCompactFactor_right (g : G) (k : K) :
    extendAcrossCompactFactor hH hK hprod f hfix (g * k) =
      extendAcrossCompactFactor hH hK hprod f hfix g := by
  obtain ⟨h, hh, k₀, hk₀, rfl⟩ := hprod g
  let h' : H := ⟨h, hh⟩
  let k' : K := ⟨k₀, hk₀⟩
  change extendAcrossCompactFactor hH hK hprod f hfix (((h' : G) * k') * k) =
    extendAcrossCompactFactor hH hK hprod f hfix ((h' : G) * k')
  rw [mul_assoc, ← Subgroup.coe_mul, extendAcrossCompactFactor_mul, extendAcrossCompactFactor_mul]

/-- A left covariance relation on `H` persists under extension across `K`. -/
theorem extendAcrossCompactFactor_left (h : H) (c : ℂ)
    (hc : ∀ h' : H, f (h * h') = c * f h') (g : G) :
    extendAcrossCompactFactor hH hK hprod f hfix ((h : G) * g) =
      c * extendAcrossCompactFactor hH hK hprod f hfix g := by
  obtain ⟨h₀, hh₀, k₀, hk₀, rfl⟩ := hprod g
  let h' : H := ⟨h₀, hh₀⟩
  let k' : K := ⟨k₀, hk₀⟩
  change extendAcrossCompactFactor hH hK hprod f hfix ((h : G) * ((h' : G) * k')) =
    c * extendAcrossCompactFactor hH hK hprod f hfix ((h' : G) * k')
  rw [← mul_assoc, ← Subgroup.coe_mul, extendAcrossCompactFactor_mul, extendAcrossCompactFactor_mul]
  exact hc h'

section OpenSubgroup

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Extend a continuous function on an open subgroup by zero outside that subgroup. -/
def extendOpenSubgroupByZero (O : OpenSubgroup A) (f : C(O, ℂ)) : C(A, ℂ) := by
  classical
  let F (a : A) : ℂ := if h : a ∈ O then f ⟨a, h⟩ else 0
  refine ⟨F, continuous_iff_continuousAt.mpr fun a => ?_⟩
  by_cases ha : a ∈ O
  · have hcomp : F ∘ (Subtype.val : O → A) = f := by
      funext a
      simp only [Function.comp_apply, F, a.property, dite_true]
    have hc : ContinuousAt (F ∘ (Subtype.val : O → A)) (⟨a, ha⟩ : O) :=
      hcomp.symm ▸ f.continuous.continuousAt
    exact (O.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff).mp hc
  · have hcont : F =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [O.isClosed.isOpen_compl.mem_nhds ha] with x hx
      exact dif_neg hx
    exact continuousAt_const.congr_of_eventuallyEq hcont

@[simp] theorem extendOpenSubgroupByZero_apply_mem (O : OpenSubgroup A) (f : C(O, ℂ))
    {a : A} (ha : a ∈ O) : extendOpenSubgroupByZero O f a = f ⟨a, ha⟩ := by
  classical
  exact dif_pos ha

@[simp] theorem extendOpenSubgroupByZero_apply_notMem (O : OpenSubgroup A) (f : C(O, ℂ))
    {a : A} (ha : a ∉ O) : extendOpenSubgroupByZero O f a = 0 := by
  classical
  exact dif_neg ha

/-- Extension by zero preserves a left covariance relation for an element of
the open subgroup. -/
theorem extendOpenSubgroupByZero_left (O : OpenSubgroup A) (f : C(O, ℂ))
    (a : O) (c : ℂ) (hc : ∀ o : O, f (a * o) = c * f o) (x : A) :
    extendOpenSubgroupByZero O f ((a : A) * x) = c * extendOpenSubgroupByZero O f x := by
  by_cases hx : x ∈ O
  · rw [extendOpenSubgroupByZero_apply_mem O f (O.mul_mem a.property hx),
      extendOpenSubgroupByZero_apply_mem O f hx]
    exact hc ⟨x, hx⟩
  · have hh : (a : A) * x ∉ O := by
      intro h
      apply hx
      have hm := O.mul_mem (O.inv_mem a.property) h
      rwa [inv_mul_cancel_left] at hm
    rw [extendOpenSubgroupByZero_apply_notMem O f hh,
      extendOpenSubgroupByZero_apply_notMem O f hx, mul_zero]

/-- Extension by zero preserves right invariance under elements of the open subgroup. -/
theorem extendOpenSubgroupByZero_right (O : OpenSubgroup A) (f : C(O, ℂ))
    (a : O) (ha : ∀ o : O, f (o * a) = f o) (x : A) :
    extendOpenSubgroupByZero O f (x * (a : A)) = extendOpenSubgroupByZero O f x := by
  by_cases hx : x ∈ O
  · rw [extendOpenSubgroupByZero_apply_mem O f (O.mul_mem hx a.property),
      extendOpenSubgroupByZero_apply_mem O f hx]
    exact ha ⟨x, hx⟩
  · have hh : x * (a : A) ∉ O := by
      intro h
      apply hx
      have hm : (x * (a : A)) * (a : A)⁻¹ ∈ O := O.mul_mem h (O.inv_mem a.property)
      rwa [mul_inv_cancel_right] at hm
    rw [extendOpenSubgroupByZero_apply_notMem O f hh, extendOpenSubgroupByZero_apply_notMem O f hx]

end OpenSubgroup

section OpenProduct

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  {M N : Subgroup A} (hM : IsClosed (M : Set A)) (hN : IsCompact (N : Set A))
  (O : OpenSubgroup A) (hMO : M ≤ O.toSubgroup) (hNO : N ≤ O.toSubgroup)
  (hMN : ∀ a ∈ O, ∃ m ∈ M, ∃ n ∈ N, a = m * n)
  (fM : C(M, ℂ)) (hfM : ∀ (m t : M), (t : A) ∈ N → fM (m * t) = fM m)

local notation "M₁" => M.comap (O.toSubgroup.subtype)
local notation "N₁" => N.comap (O.toSubgroup.subtype)

include hM in
private theorem isClosed_comap_openFactor : IsClosed (M₁ : Set O) :=
  hM.preimage continuous_subtype_val

include hN hNO in
private theorem isCompact_comap_openFactor : IsCompact (N₁ : Set O) := by
  have h : Subtype.val '' (N₁ : Set O) = (N : Set A) := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      exact ⟨⟨a, hNO ha⟩, ha, rfl⟩
  exact IsEmbedding.subtypeVal.isCompact_iff.mpr (h.symm ▸ hN)

include hMO hNO hMN in
private theorem openFactor_product (a : O) : ∃ m ∈ M₁, ∃ n ∈ N₁, a = m * n := by
  obtain ⟨m, hm, n, hn, he⟩ := hMN (a : A) a.property
  exact ⟨⟨m, hMO hm⟩, hm, ⟨n, hNO hn⟩, hn, Subtype.ext he⟩

private def openFactorFunction : C(M₁, ℂ) :=
  ⟨fun m => fM ⟨(m.val : A), m.property⟩,
    fM.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

include hfM in
private theorem openFactorFunction_fixed (m t : M₁) (ht : (t : O) ∈ N₁) :
    openFactorFunction O fM (m * t) = openFactorFunction O fM m :=
  hfM ⟨m.val, m.property⟩ ⟨t.val, t.property⟩ ht

/-- Extend across a compact factor in an open subgroup and by zero on its complement. -/
def extendAcrossOpenCompactProduct : C(A, ℂ) := by
  letI : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  letI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  letI : SecondCountableTopology O := IsEmbedding.subtypeVal.secondCountableTopology
  exact extendOpenSubgroupByZero O
    (extendAcrossCompactFactor (isClosed_comap_openFactor hM O)
      (isCompact_comap_openFactor hN O hNO) (openFactor_product O hMO hNO hMN)
      (openFactorFunction O fM) (openFactorFunction_fixed O fM hfM))

@[simp] theorem extendAcrossOpenCompactProduct_mul (m : M) (n : N) :
    extendAcrossOpenCompactProduct hM hN O hMO hNO hMN fM hfM ((m : A) * n) = fM m := by
  letI : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  letI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  letI : SecondCountableTopology O := IsEmbedding.subtypeVal.secondCountableTopology
  let m₁ : M₁ := ⟨⟨m, hMO m.property⟩, m.property⟩
  let n₁ : N₁ := ⟨⟨n, hNO n.property⟩, n.property⟩
  let E := extendAcrossCompactFactor (isClosed_comap_openFactor hM O)
    (isCompact_comap_openFactor hN O hNO) (openFactor_product O hMO hNO hMN)
    (openFactorFunction O fM) (openFactorFunction_fixed O fM hfM)
  change extendOpenSubgroupByZero O E ((m : A) * n) = fM m
  rw [extendOpenSubgroupByZero_apply_mem O E (O.mul_mem (hMO m.property) (hNO n.property))]
  change E ((m₁ : O) * n₁) = fM m
  rw [extendAcrossCompactFactor_mul]
  rfl

@[simp] theorem extendAcrossOpenCompactProduct_apply_notMem {a : A} (ha : a ∉ O) :
    extendAcrossOpenCompactProduct hM hN O hMO hNO hMN fM hfM a = 0 := by
  exact extendOpenSubgroupByZero_apply_notMem _ _ ha

end OpenProduct

end Langlands.CompactFactorization
