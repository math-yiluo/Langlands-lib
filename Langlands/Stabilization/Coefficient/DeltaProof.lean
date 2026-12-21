import Langlands.Stabilization.Coefficient.Delta
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof

/-! # The two central index formulas for the twisted coefficient -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter
open scoped Pointwise

universe u

namespace Delta

section Groups

variable {G : Type*} [Group G]

/-- The second isomorphism theorem inside the normalizer of `N`. -/
private theorem index_sup {H N : Subgroup G} (h : H ≤ Subgroup.normalizer N) :
    N.relIndex (H ⊔ N) = N.relIndex H := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer h
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient H N h).toEquiv.symm

/-- Factor `[U : N]` by the intersection with `H`, when `U` is central in `H ⊔ U`. -/
theorem index_product {N U H : Subgroup G} (hn : N ≤ U)
    (hc : U ≤ Subgroup.centralizer (H ⊔ U : Subgroup G)) :
    N.relIndex (U ⊓ H) * (H ⊔ N).relIndex (H ⊔ U) = N.relIndex U := by
  have hHN : H ≤ Subgroup.normalizer N := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer _)
    intro x hx
    exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
      (Subgroup.mem_centralizer_iff.mp (hc (hn hy)) x (Subgroup.mem_sup_left hx)).symm
  have hUR : U ≤ Subgroup.normalizer (H ⊔ N : Subgroup G) := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer _)
    exact hc.trans (Subgroup.centralizer_le (show H ⊔ N ≤ H ⊔ U from sup_le_sup_left hn _))
  have hmeet : (H ⊔ N) ⊓ U = (U ⊓ H) ⊔ N := by
    apply le_antisymm _ (sup_le (le_inf (inf_le_right.trans le_sup_left) inf_le_left)
      (le_inf le_sup_right hn))
    rintro x ⟨hx, hu⟩
    change x ∈ (↑(H ⊔ N) : Set G) at hx
    rw [Subgroup.coe_mul_of_left_le_normalizer_right H N hHN] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact Subgroup.mul_mem_sup ⟨(U.mul_mem_cancel_right (hn hz)).mp hu, hy⟩ hz
  have hsup : U ⊔ (H ⊔ N) = H ⊔ U := by
    rw [sup_left_comm, sup_eq_left.mpr hn]
  rw [← hsup, index_sup hUR, ← index_sup (inf_le_right.trans hHN), ← hmeet,
    Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.mpr le_sup_right]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem neutral_eq (U : Subgroup G) :
    (neutral U : Set G) = connectedComponentIn (U : Set G) 1 := by
  rw [connectedComponentIn_eq_image (show (1 : G) ∈ (U : Set G) from U.one_mem)]
  rfl

theorem neutral_le (U : Subgroup G) : neutral U ≤ U := by
  change (neutral U : Set G) ⊆ U
  rw [neutral_eq]
  exact connectedComponentIn_subset _ _

/-- If the identity component of `V` is contained in `U`, it is contained in `U⁰`. -/
theorem neutral_le_neutral {U V : Subgroup G} (h : neutral V ≤ U) : neutral V ≤ neutral U := by
  change (neutral V : Set G) ⊆ (U : Set G) at h
  change (neutral V : Set G) ⊆ (neutral U : Set G)
  rw [neutral_eq] at h
  rw [neutral_eq, neutral_eq]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn V.one_mem) h

theorem neutral_relIndex (U : Subgroup G) : (neutral U).relIndex U = componentOrder U := by
  rw [Subgroup.relIndex, Subgroup.subgroupOf, neutral,
    Subgroup.comap_map_eq_self_of_injective U.subtype_injective]
  rfl

end Groups

section Centres

variable {W : Type u} [Group W]

private theorem centralizes_dual {G : Type*} [Group G] (B : Subgroup (G × W))
    {z : G} (hz : MonoidHom.inl G W z ∈ Subgroup.centralizer (B : Set (G × W))) :
    z ∈ Subgroup.centralizer (B.comap (MonoidHom.inl G W) : Set G) := by
  refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz (MonoidHom.inl G W x) hx)

theorem fixedG_le_center (L : TwistedMatrixLGroup W) : fixedG L ≤ center L.toMatrixLGroup :=
  fun _ hz => ⟨hz.1, centralizes_dual L.group hz.2⟩

variable [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}

theorem fixedH_le_centreH (D : EndoscopicDatum L a) : fixedH D ≤ centreH D :=
  fun _ hz => ⟨hz.1, centralizes_dual D.group hz.2⟩

theorem fixedG_centralizes_group (D : EndoscopicDatum L a) {x : ComplexGL L.n} (hx : x ∈ fixedG L) :
    MonoidHom.inl (ComplexGL L.n) W x ∈ Subgroup.centralizer (D.group : Set (ComplexGL L.n × W)) :=
  Subgroup.mem_centralizer_iff.mpr fun y hy => Subgroup.mem_centralizer_iff.mp hx.2 y (D.le hy)

/-- Ambient fixed elements in the endoscopic dual commute with all endoscopic lifts. -/
theorem fixedG_inf_dual (D : EndoscopicDatum L a) :
    fixedG L ⊓ D.dual = fixedG L ⊓ fixedH D := by
  refine le_antisymm ?_ (inf_le_inf_left _ inf_le_left)
  rintro z ⟨hz, hd⟩
  exact ⟨hz, hd, fixedG_centralizes_group D hz⟩

theorem overlap_eq (D : EndoscopicDatum L a) : overlap D = neutral (fixedG L) ⊓ fixedH D := by
  refine le_antisymm ?_ (inf_le_inf_left _ (fixedH_le_centreH D))
  rintro z ⟨hn, hc⟩
  have hz : z ∈ fixedG L ⊓ D.dual := ⟨neutral_le _ hn, hc.1⟩
  rw [fixedG_inf_dual] at hz
  exact ⟨hn, hz.2⟩

/-- The ambient dual and the image of an endoscopic section generate the L-group. -/
theorem center_inf_fixedH_le (D : EndoscopicDatum L a) :
    center L.toMatrixLGroup ⊓ fixedH D ≤ fixedG L := by
  rintro z ⟨hc, hv⟩
  refine ⟨hc.1, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  obtain ⟨c, -, hsec⟩ := D.split
  obtain ⟨hy, hproj⟩ := hsec x.2
  let g := x.1 * (c x.2).1⁻¹
  have hg : MonoidHom.inl (ComplexGL L.n) W g = x * (c x.2)⁻¹ := by
    apply Prod.ext
    · rfl
    · simp [hproj]
  have hdual : g ∈ L.dual := by
    change MonoidHom.inl (ComplexGL L.n) W g ∈ L.group
    rw [hg]
    exact L.group.mul_mem hx (L.group.inv_mem (D.le hy))
  have hcomm := congrArg (MonoidHom.inl (ComplexGL L.n) W)
    (Subgroup.mem_centralizer_iff.mp hc.2 g hdual)
  rw [map_mul _ g z, map_mul _ z g] at hcomm
  have hlift := Subgroup.mem_centralizer_iff.mp hv.2 _ hy
  have hprod : MonoidHom.inl (ComplexGL L.n) W g * c x.2 = x := by rw [hg, inv_mul_cancel_right]
  exact hprod ▸ (show Commute (MonoidHom.inl (ComplexGL L.n) W g * c x.2)
    (MonoidHom.inl (ComplexGL L.n) W z) from Commute.mul_left hcomm hlift)

theorem neutral_fixedH_le (hell : D.IsElliptic) : neutral (fixedH D) ≤ neutral (fixedG L) := by
  apply neutral_le_neutral
  apply le_trans _ (center_inf_fixedH_le D)
  refine le_inf ?_ (neutral_le _)
  change (neutral (fixedH D) : Set (ComplexGL L.n)) ⊆ center L.toMatrixLGroup
  rw [neutral_eq]
  apply Set.Subset.trans _ hell
  apply connectedComponentIn_mono
  intro z hz
  exact ⟨hz.1, fun x hx => (Subgroup.mem_centralizer_iff.mp hz.2 x hx).symm⟩

theorem neutral_overlap (hell : D.IsElliptic) : neutral (overlap D) = neutral (fixedH D) := by
  rw [overlap_eq]
  exact le_antisymm (neutral_le_neutral ((neutral_le _).trans inf_le_right))
    (neutral_le_neutral (le_inf (neutral_fixedH_le hell) (neutral_le _)))

/-- Conjugation by a fixed central element changes `D.s` by a central factor
and induces the identity on the endoscopic dual. -/
theorem fixedG_le_outKernel {F : Type} [Field F] [NumberField F] (A : GlobalData F D) :
    fixedG L ≤ D.outKernel := by
  intro x hx
  have hc := fixedG_le_center L hx
  have hn : MonoidHom.inl (ComplexGL L.n) W x ∈ Subgroup.normalizer D.group :=
    Subgroup.centralizer_le_normalizer _ (fixedG_centralizes_group D hx)
  obtain ⟨y, hy, -⟩ := A.twist ⟨x⁻¹, (center L.toMatrixLGroup).inv_mem hc⟩
  refine ⟨⟨hx.1, Subgroup.conjAct_pointwise_smul_eq_self hn, x * y.val,
    (center L.toMatrixLGroup).mul_mem hc y.property, ?_⟩, 1, D.dual.one_mem, ?_⟩
  · have hcomm := Subgroup.mem_centralizer_iff.mp y.property.2 _ D.s_mem
    change y.val = L.twist * x⁻¹ * L.twist⁻¹ at hy
    calc x * D.s * x⁻¹ = x * ((D.s * L.twist⁻¹) * y.val) * L.twist := by rw [hy]; group
      _ = x * y.val * D.s := by rw [hcomm]; group
  · intro z hz
    rw [← Subgroup.mem_centralizer_iff.mp hc.2 z (D.dual_le hz), mul_inv_cancel_right,
      one_mul, inv_one, mul_one]

/-- The overlap and the fixed endoscopic centre share their identity component. -/
theorem factor_fixedH (hell : D.IsElliptic) :
    componentOrder (overlap D) * (neutral (fixedG L)).relIndex (fixedH D) =
      componentOrder (fixedH D) := by
  have ht : overlap D ≤ fixedH D := (overlap_eq D).le.trans inf_le_right
  have h := Subgroup.relIndex_mul_relIndex _ _ _ (neutral_le _) ht
  rw [neutral_relIndex, neutral_overlap hell, neutral_relIndex, overlap_eq,
    Subgroup.inf_relIndex_right] at h
  rw [overlap_eq]
  exact h

/-- Index identity from the first exact sequence of VI.6.2, pp. 706–707. -/
theorem factor_fixedG (D : EndoscopicDatum L a) :
    (neutral (fixedG L)).relIndex (fixedG L ⊓ fixedH D) *
      (D.dual ⊔ neutral (fixedG L)).relIndex (D.dual ⊔ fixedG L) = componentOrder (fixedG L) := by
  rw [← neutral_relIndex, ← fixedG_inf_dual D]
  apply index_product (neutral_le _)
  have h : D.dual ⊔ fixedG L ≤ L.dual := sup_le D.dual_le inf_le_left
  exact (fixedG_le_center L).trans (inf_le_right.trans (Subgroup.centralizer_le h))

/-- Index identity from the second exact sequence of VI.6.2, p. 706. -/
theorem factor_overlap_index (D : EndoscopicDatum L a) :
    (neutral (fixedG L)).relIndex (fixedG L ⊓ fixedH D) * barredCentreOrder D =
      (neutral (fixedG L)).relIndex (fixedH D) := by
  rw [barredCentreOrder, Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.mpr (neutral_le _)]

end Centres

private theorem cancel_indices {u v t q i b r : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hV : t * q = v) (hU : i * r = u) (hQ : i * b = q) :
    0 < t ∧ 0 < b ∧ 0 < r ∧
    (u : ℚ) * (v : ℚ)⁻¹ * t = (u : ℚ) / q ∧ (u : ℚ) * (v : ℚ)⁻¹ * t = (r : ℚ) / b := by
  have hvt : t * q ≠ 0 := hV.trans_ne hv.ne'
  have hur : i * r ≠ 0 := hU.trans_ne hu.ne'
  have ht := left_ne_zero_of_mul hvt
  have hi := left_ne_zero_of_mul hur
  have hb := right_ne_zero_of_mul (hQ.trans_ne (right_ne_zero_of_mul hvt))
  have first : (u : ℚ) * (v : ℚ)⁻¹ * t = (u : ℚ) / q := by
    rw [← hV, Nat.cast_mul, ← div_eq_mul_inv, div_mul_eq_mul_div, mul_comm (u : ℚ)]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ht)
  refine ⟨Nat.pos_of_ne_zero ht, Nat.pos_of_ne_zero hb,
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hur), first, first.trans ?_⟩
  rw [← hU, ← hQ, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hi)

end Delta

theorem deltaFacts : DeltaStatement.{u} := by
  intro W _ _ F _ _ L a D A
  obtain ⟨-, -, -, -, -, -, hu, hv, -⟩ := fixedCoordinates A
  exact ⟨Delta.overlap_eq D, Delta.neutral_fixedH_le A.elliptic, Delta.neutral_overlap A.elliptic,
    Delta.fixedG_le_outKernel A, Delta.cancel_indices hu hv (Delta.factor_fixedH A.elliptic)
      (Delta.factor_fixedG D) (Delta.factor_overlap_index D)⟩

end Langlands.Stabilization.Coefficient
