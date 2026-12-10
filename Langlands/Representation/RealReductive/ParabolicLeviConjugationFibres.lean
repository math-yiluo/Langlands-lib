import Langlands.Geometry.Manifold.LinearLieGroup.SubgroupConjugationQuotient
import Langlands.Representation.RealReductive.InducedCartanCharacterStatement
import Langlands.Representation.RealReductive.ParabolicLeviConjugationJacobian
import Langlands.Representation.RealReductive.StrongRegularityHaar
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof
import Langlands.Representation.RealReductive.ZeroReductiveProjection

/-! # The strongly regular fibres of Levi conjugation -/

noncomputable section

open Function Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "Q" => ConjugationQuotient P.leviSliceRange
local notation "eG" => R.zeroGroupUnitsEquiv
local notation "eL" => P.leviSliceRangeEquiv
local notation "mkQ" => ConjugationQuotient.mk P.leviSliceRange

/-- The descended conjugation map from the Levi slice quotient to the zero group. -/
def leviConjugation : Q → R.zeroGroup :=
  (eG).symm ∘ ConjugationQuotient.conjugate P.leviSliceRange

@[fun_prop] theorem continuous_leviConjugation : Continuous P.leviConjugation :=
  (eG).symm.continuous.comp (ConjugationQuotient.continuous_conjugate _)

@[simp] theorem leviConjugation_mk (x : R.zeroGroup) (z : P.leviSlice) :
    P.leviConjugation (mkQ (eG x) (eL z)) = x⁻¹ * (z : R.zeroGroup) * x := by
  change (eG).symm ((eG x)⁻¹ * eG (z : R.zeroGroup) * eG x) = _
  rw [← map_inv, ← map_mul, ← map_mul, (eG).symm_apply_apply]

private theorem leviConjugation_mk_eq_mk_iff {x y : R.zeroGroup} {z w : P.leviSlice} :
    mkQ (eG x) (eL z) = mkQ (eG y) (eL w) ↔
      ∃ a : P.leviSlice, (a : R.zeroGroup) * x = y ∧ a * z * a⁻¹ = w := by
  rw [ConjugationQuotient.mk_eq_mk_iff]
  constructor
  · rintro ⟨b, hb, hzw⟩
    let a := (eL).symm b
    rw [← (eL).apply_symm_apply b] at hb hzw
    have h : ((eL a : P.leviSliceRange) : R.zeroGroupToUnits.range) = eG (a : R.zeroGroup) :=
      rfl
    exact ⟨a, (eG).injective (by simpa only [map_mul, ← h] using hb),
      (eL).injective (by simpa only [map_mul, map_inv] using hzw)⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨eL a, by rw [map_mul]; rfl, by rw [map_mul, map_mul, map_inv]⟩

private theorem centralizer_le_leviSlice {z : P.leviSlice}
    (hz : R.IsStronglyRegular (z : R.zeroGroup)) :
    Subgroup.centralizer {(z : R.zeroGroup)} ≤ P.leviSlice := by
  intro a ha
  change (a : G) ∈ P.leviSubgroup
  apply P.mem_leviSubgroup.mpr
  intro X hX
  let Y : R.lieAlgebra := ⟨X, P.splitPart_le hX⟩
  have hY : Y ∈ R.fixedSubalgebra (z : G) := by
    apply R.mem_fixedSubalgebra.mpr
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    change R.ad (z : G) X = X
    have hzL : (z : G) ∈ P.leviSubgroup := z.property
    exact P.mem_leviSubgroup.mp hzL X hX
  rw [R.ad_apply]
  simpa only [R.coe_adjoint_apply] using
    congrArg Subtype.val (R.mem_cartanSubgroup.mp (hz.2 ha) Y hY)

private theorem zeroProjection_mem_leviSlice (hI : R.IsInnerType) (m : P.leviSubgroup) :
    R.zeroProjection hI (m : G) ∈ P.leviSlice := by
  have hcenter : Subgroup.center G ≤ P.leviSubgroup := by
    intro a ha
    apply P.mem_leviSubgroup.mpr
    intro X hX
    rw [R.ad_apply]
    simpa only [R.coe_adjoint_apply] using
      congrArg Subtype.val (R.adjoint_eq_self_of_mem_center ha ⟨X, P.splitPart_le hX⟩)
  change (R.zeroProjection hI (m : G) : G) ∈ P.leviSubgroup
  rw [eq_mul_inv_iff_mul_eq.mpr (R.zeroProjection_mul_splitProjection hI (m : G))]
  exact P.leviSubgroup.mul_mem m.property (P.leviSubgroup.inv_mem
    (hcenter (R.splitComponent_le_center hI (R.splitProjection hI (m : G)).property)))

private theorem leviConjugation_mk_eq_of_eq {x y : R.zeroGroup} {z : P.leviSlice}
    (hz : R.IsStronglyRegular (z : R.zeroGroup))
    (hxy : x⁻¹ * (z : R.zeroGroup) * x = y⁻¹ * (z : R.zeroGroup) * y) :
    mkQ (eG x) (eL z) = mkQ (eG y) (eL z) := by
  have ha : y * x⁻¹ * (z : R.zeroGroup) = (z : R.zeroGroup) * (y * x⁻¹) := by
    calc
      _ = y * (x⁻¹ * (z : R.zeroGroup) * x) * x⁻¹ := by group
      _ = y * (y⁻¹ * (z : R.zeroGroup) * y) * x⁻¹ := by rw [hxy]
      _ = _ := by group
  let a : P.leviSlice := ⟨y * x⁻¹,
    P.centralizer_le_leviSlice hz (Subgroup.mem_centralizer_singleton_iff.mpr ha)⟩
  refine (P.leviConjugation_mk_eq_mk_iff).2 ⟨a, ?_, ?_⟩
  · change y * x⁻¹ * x = y
    group
  · apply Subtype.ext
    change (y * x⁻¹) * (z : R.zeroGroup) * (y * x⁻¹)⁻¹ = z
    rw [ha]
    group

variable {P} {g : R.zeroGroup} {s : Finset P.leviSubgroup}

private def representativeConjugator (hs : P.IsLeviClassRepresentatives g s)
    (r : {z // z ∈ s}) : R.zeroGroup :=
  (hs.1 r r.2).choose

private theorem representative_eq_conjugate (hs : P.IsLeviClassRepresentatives g s)
    (r : {z // z ∈ s}) :
    ((r : P.leviSubgroup) : G) =
      ((representativeConjugator hs r * g * (representativeConjugator hs r)⁻¹ : R.zeroGroup) : G) :=
  (hs.1 r r.2).choose_spec

private def representativeSlice (hs : P.IsLeviClassRepresentatives g s) (r : {z // z ∈ s}) :
    P.leviSlice :=
  ⟨representativeConjugator hs r * g * (representativeConjugator hs r)⁻¹, by
    change ((representativeConjugator hs r * g * (representativeConjugator hs r)⁻¹ :
      R.zeroGroup) : G) ∈ P.leviSubgroup
    rw [← representative_eq_conjugate hs r]
    exact (r : P.leviSubgroup).property⟩

private def representativeFiberPoint (hs : P.IsLeviClassRepresentatives g s) (r : {z // z ∈ s}) :
    {q : Q // P.leviConjugation q = g} :=
  ⟨mkQ (eG (representativeConjugator hs r)) (eL (representativeSlice hs r)), by
    rw [P.leviConjugation_mk]
    unfold representativeSlice
    change _⁻¹ * (_ * g * _⁻¹) * _ = g
    group⟩

private theorem representativeFiberPoint_injective (hs : P.IsLeviClassRepresentatives g s) :
    Injective (representativeFiberPoint hs) := by
  intro r t h
  obtain ⟨a, _, ha⟩ := (P.leviConjugation_mk_eq_mk_iff).1
    (congrArg Subtype.val h)
  let x := representativeConjugator hs r
  have hx : ((x * g * x⁻¹ : R.zeroGroup) : G) ∈ P.leviSubgroup :=
    (representativeSlice hs r).property
  obtain ⟨_, _, huniq⟩ := hs.2 x hx
  have hr := huniq r ⟨r.2, 1, by simpa using representative_eq_conjugate hs r⟩
  have ht := huniq t ⟨t.2, ⟨(a : G), a.property⟩, by
    rw [representative_eq_conjugate hs t]
    exact (congrArg (fun z : P.leviSlice => (z : G)) ha).symm⟩
  exact Subtype.ext (hr.trans ht.symm)

private theorem representativeFiberPoint_surjective (hR : R.IsConnectedRealPoints)
    (hg : R.IsStronglyRegular g) (hs : P.IsLeviClassRepresentatives g s) :
    Surjective (representativeFiberPoint hs) := by
  rintro ⟨q, hq⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.exists_rep q
  let x := (eG).symm a
  let z := (eL).symm b
  have hx : eG x = a := (eG).apply_symm_apply a
  have hz : eL z = b := (eL).apply_symm_apply b
  change P.leviConjugation (mkQ a b) = g at hq
  rw [← hx, ← hz, P.leviConjugation_mk] at hq
  have hzg : (z : R.zeroGroup) = x * g * x⁻¹ := by
    rw [← hq]
    group
  obtain ⟨r, ⟨hr, m, hm⟩, _⟩ := hs.2 x (by rw [← hzg]; exact z.property)
  let t : {z // z ∈ s} := ⟨r, hr⟩
  let y := representativeConjugator hs t
  let w := representativeSlice hs t
  let hI := connectedRealPointsInnerType 𝔸 G R hR
  let m₀ : P.leviSlice := ⟨R.zeroProjection hI (m : G), P.zeroProjection_mem_leviSlice hI m⟩
  have hmw : m₀ * z * m₀⁻¹ = w := by
    apply Subtype.ext
    change R.zeroProjection hI (m : G) * (z : R.zeroGroup) *
      (R.zeroProjection hI (m : G))⁻¹ = y * g * y⁻¹
    rw [← hzg] at hm
    rw [representative_eq_conjugate hs t] at hm
    simpa only [map_mul, map_inv, R.zeroProjection_zeroGroup] using
      (congrArg (R.zeroProjection hI) hm).symm
  have hw : R.IsStronglyRegular (w : R.zeroGroup) := R.isStronglyRegular_conj y hg
  have hxy : y⁻¹ * (w : R.zeroGroup) * y =
      ((m₀ : R.zeroGroup) * x)⁻¹ * (w : R.zeroGroup) * ((m₀ : R.zeroGroup) * x) := by
    calc
      _ = g := by change y⁻¹ * (y * g * y⁻¹) * y = g; group
      _ = _ := by rw [← hq, ← hmw]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  refine ⟨t, Subtype.ext ?_⟩
  change mkQ (eG y) (eL w) = mkQ a b
  rw [← hx, ← hz]
  exact (P.leviConjugation_mk_eq_of_eq hw hxy).trans
    ((P.leviConjugation_mk_eq_mk_iff).2 ⟨m₀, rfl, hmw⟩).symm

/-- Levi class representatives index the fibre of Levi conjugation at a strongly regular
element of the zero group. -/
def leviConjugationFiberEquiv (hR : R.IsConnectedRealPoints)
    (hg : R.IsStronglyRegular g) (hs : P.IsLeviClassRepresentatives g s) :
    {z // z ∈ s} ≃ {q : Q // P.leviConjugation q = g} :=
  Equiv.ofBijective (representativeFiberPoint hs)
    ⟨representativeFiberPoint_injective hs, representativeFiberPoint_surjective hR hg hs⟩

/-- A fibre point corresponding to a representative admits that representative as its
Levi slice coordinate. -/
theorem leviConjugationFiberEquiv_apply (hR : R.IsConnectedRealPoints)
    (hg : R.IsStronglyRegular g) (hs : P.IsLeviClassRepresentatives g s) (r : {z // z ∈ s}) :
    ∃ (x : R.zeroGroup) (z : P.leviSlice), (z : G) = ((r : P.leviSubgroup) : G) ∧
      (P.leviConjugationFiberEquiv hR hg hs r : Q) = mkQ (eG x) (eL z) :=
  ⟨representativeConjugator hs r, representativeSlice hs r,
    (representative_eq_conjugate hs r).symm, rfl⟩

end Langlands.RealReductive.ParabolicPair
