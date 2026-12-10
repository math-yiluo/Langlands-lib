import Langlands.Covering.KazhdanPatterson.KPMirabolicColumnLocalization
import Langlands.Covering.KazhdanPatterson.KPMirabolicRankGeometry
import Langlands.Representation.Whittaker.TopDerivativeCoinvariantComparison
import Langlands.Representation.Jacquet.RelationsRestriction
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Character averaging in the covered mirabolic rank induction -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open GeneralLinear (mirabolic)
open GeneralLinear.Mirabolic
open AllFieldBZ.Derivative.Mirabolic (latticeBox radicalBox isCompact_radicalBox
  coordinateCharacter coordinateCharacter_eq_of_sub_mem
  isOpen_ker_coordinateCharacter exists_latticeBox_subset mem_latticeBox_of_forall_character_eq_one)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open RankinSelberg (lastRow lastRow_mul_eq_vecMul lastRow_image_mem_nhds lastRow_ne_zero)
open Whittaker (entrywiseCharacter)
open Whittaker.TopDerivativeComparison (entrywiseCharacter_radical entrywiseCharacter_successor)
open Jacquet.Localization (relations sub_mem_relations isSmooth_quotient mk_apply_subgroup)
open MirabolicColumn
open ProductLeviChamber (twoBlock)
open scoped Matrix Topology

universe u v w

section RowCharacters

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {k : ℕ}

private abbrev fieldData (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F

private abbrev rowCharacter (ψ : UnitaryAdditiveCharacter F) (a : Fin (k + 1) → F) :
    radical (k + 1) F →* ℂˣ :=
  coordinateCharacter (fieldData F) ψ k a

private theorem rowCharacter_apply (ψ : UnitaryAdditiveCharacter F) (a : Fin (k + 1) → F)
    (d : radical (k + 1) F) :
    (rowCharacter ψ a d : ℂ) = ψ.complex (a ⬝ᵥ radicalCoordinates d) :=
  rfl

private abbrev standardRow (k : ℕ) (F : Type u) [Field F] : Fin (k + 1) → F :=
  lastRow (1 : GeneralLinear (k + 1) F)

private theorem rowCharacter_standard (ψ : UnitaryAdditiveCharacter F)
    (d : radical (k + 1) F) :
    (rowCharacter ψ (standardRow k F) d : ℂ) =
      (entrywiseCharacter ψ.complex (k + 2) (radicalToUpperUnipotent d) : ℂ) := by
  rw [rowCharacter_apply, entrywiseCharacter_radical,
    Derivative.Mirabolic.theta_apply]
  simp [standardRow, lastRow, Matrix.one_apply, dotProduct, eq_comm]

private theorem rowCharacter_transform (ψ : UnitaryAdditiveCharacter F)
    (a : Fin (k + 1) → F) (A : GeneralLinear (k + 1) F) (d : radical (k + 1) F) :
    rowCharacter ψ a (radicalElement (A.val *ᵥ radicalCoordinates d)) =
      rowCharacter ψ (a ᵥ* A.val) d := by
  apply Units.ext
  simp only [rowCharacter_apply, radicalCoordinates_element, Matrix.dotProduct_mulVec]

private theorem exists_character_ne_on_box (ψ : UnitaryAdditiveCharacter F)
    (a b : Fin (k + 1) → F) (M : ℤ)
    (h : a - b ∉ latticeBox (fieldData F) (k + 1) ((fieldData F).additiveConductor ψ - M)) :
    ∃ d ∈ radicalBox (fieldData F) k M, rowCharacter ψ a d ≠ rowCharacter ψ b d := by
  by_contra hn
  push Not at hn
  apply h
  apply mem_latticeBox_of_forall_character_eq_one (fieldData F) ψ
  intro c hc
  let cF : Fin (k + 1) → F := c
  have hd : radicalElement cF ∈ radicalBox (fieldData F) k M := by
    change radicalCoordinates (radicalElement cF) ∈ latticeBox (fieldData F) (k + 1) M
    rw [radicalCoordinates_element]
    exact hc
  have he : (rowCharacter ψ a (radicalElement cF) : ℂ) =
      (rowCharacter ψ b (radicalElement cF) : ℂ) :=
    congrArg (fun z : ℂˣ => (z : ℂ)) (hn (radicalElement cF) hd)
  rw [rowCharacter_apply, rowCharacter_apply, radicalCoordinates_element,
    UnitaryAdditiveCharacter.complex_apply, UnitaryAdditiveCharacter.complex_apply] at he
  have he' : ψ (a ⬝ᵥ cF) = ψ (b ⬝ᵥ cF) := Subtype.ext he
  change ψ.toAddChar (cF ⬝ᵥ (a - b)) = 1
  rw [dotProduct_comm cF (a - b), sub_dotProduct, ψ.toAddChar.map_sub_eq_div, he', div_self']

private theorem exists_nontrivial_on_coordinate (ψ : UnitaryAdditiveCharacter F)
    (a : Fin (k + 1) → F) {i : Fin (k + 1)} (hi : a i ≠ 0) :
    ∃ c : Fin (k + 1) → F, (∀ j, j ≠ i → c j = 0) ∧
      (rowCharacter ψ a (radicalElement c) : ℂ) ≠ 1 := by
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h
    push Not at h
    exact ψ.nontrivial (DFunLike.ext _ _ fun t => by simpa using h t)
  let c : Fin (k + 1) → F := Pi.single i (t / a i)
  refine ⟨c, fun j hj => Pi.single_eq_of_ne hj _, ?_⟩
  rw [rowCharacter_apply, radicalCoordinates_element, dotProduct_single,
    mul_div_cancel₀ _ hi, UnitaryAdditiveCharacter.complex_apply]
  exact fun h => ht (Subtype.ext h)

end RowCharacters

/-- A form transforming by the entrywise character under the split upper unipotent group. -/
abbrev IsWhittakerForm {F : Type u} [Field F] [TopologicalSpace F] {r : ℕ}
    {E : Type u} [Group E] [TopologicalSpace E]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (C : Cover F r E)
    (ρ : Representation ℂ E V) (ψ : UnitaryAdditiveCharacter F) (ℓ : Module.Dual ℂ V) : Prop :=
  ∀ u v, ℓ (ρ (C.lift u) v) = (entrywiseCharacter ψ.complex (r + 1) u : ℂ) • ℓ v

section Actions

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {k : ℕ}
  {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {Y : Type w} [AddCommGroup Y] [Module ℂ Y]
  (C : Cover F (k + 1) E) (ρ : Representation ℂ E V) (ψ : UnitaryAdditiveCharacter F)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem act_conj (g x : E) (v : V) :
    ρ g (ρ x v) = ρ (g * x * g⁻¹) (ρ g v) := by
  simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

private abbrev columnAction := ρ.comp C.column

private abbrev columnRelations : Submodule ℂ V :=
  fullRelations (columnAction C ρ) (rowCharacter ψ (standardRow k F))

/-- Ordinary coinvariant relations for the lifted two-block radical. -/
abbrev cutRelations {r : ℕ} (C : Cover F r E) (m : ℕ) (hm : 0 < m) (hmr : m < r + 1) :
    Submodule ℂ V :=
  relations ρ (C.cut m hm hmr) 1

/-- Every translate of the vector belongs to the relations for each proper standard cut. -/
abbrev TranslatesInCuts {r : ℕ} (C : Cover F r E) (x : V) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (hmr : m < r + 1) (g : E), ρ g x ∈ cutRelations ρ C m hm hmr

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsTopologicalGroup E] in
private theorem cutRelations_stable (m : ℕ) (hm : 0 < m) (hmk : m < k + 2)
    (d : radical (k + 1) F) :
    cutRelations ρ C m hm hmk ≤ (cutRelations ρ C m hm hmk).comap (columnAction C ρ d) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, v⟩, rfl⟩
  have hp : (C.proj (C.column d)).val ∈ (twoBlock (k + 2) m hm hmk).parabolic F := by
    rw [C.proj_column, ← radicalElement_coordinates d]
    exact radicalElement_mem_parabolic hm hmk _
  let u' : C.cut m hm hmk := ⟨_, C.conj_mem_cut m hm hmk hp u.property⟩
  change ρ (C.column d) (ρ u.val v - (↑((1 : C.cut m hm hmk →* ℂˣ) u) : ℂ) • v) ∈
    cutRelations ρ C m hm hmk
  simpa only [map_sub, MonoidHom.one_apply, Units.val_one, one_smul,
    act_conj ρ (C.column d) u.val v] using
    (show ρ (C.column d) (ρ u.val v - v) ∈ cutRelations ρ C m hm hmk by
      rw [map_sub, act_conj]
      simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using
        sub_mem_relations ρ (C.cut m hm hmk) 1 u' (ρ (C.column d) v))

omit [IsTopologicalGroup E] in
private theorem columnRelations_stable (g : C.predecessorSubgroup) :
    columnRelations C ρ ψ ≤ (columnRelations C ρ ψ).comap
      ((ρ.comp C.predecessorSubgroup.subtype) g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨d, v⟩, rfl⟩
  let d' := radicalElement ((C.linearPart g.val).val *ᵥ radicalCoordinates d.val)
  have hr : lastRow (C.linearPart g.val) = standardRow k F := by
    have he : C.linearPart g.val = (C.predecessor.proj g).val := by
      change projection (C.proj g.val) = _
      rw [← C.successor_predecessor_proj, projection_successor]
    rw [he]
    exact (RankinSelberg.mem_mirabolic_iff_lastRow _).mp (C.predecessor.proj g).property
  have hc : rowCharacter ψ (standardRow k F) d' = rowCharacter ψ (standardRow k F) d.val := by
    rw [rowCharacter_transform, ← lastRow_mul_eq_vecMul, one_mul, hr]
  change ρ g.val (ρ (C.column d.val) v - (rowCharacter ψ (standardRow k F) d.val : ℂ) • v) ∈
    columnRelations C ρ ψ
  rw [map_sub, map_smul, act_conj ρ g.val, C.conj_column, ← hc]
  exact sub_mem_fullRelations (columnAction C ρ) _ d' (ρ g.val v)

private abbrev predecessorAction : Representation ℂ C.predecessorSubgroup
    (V ⧸ columnRelations C ρ ψ) :=
  Representation.quotient (ρ.comp C.predecessorSubgroup.subtype) _ (columnRelations_stable C ρ ψ)

omit [IsTopologicalGroup E] in
private theorem isSmooth_predecessorAction (hρ : IsSmooth ρ) :
    IsSmooth (predecessorAction C ρ ψ) :=
  isSmooth_quotient _ (isSmooth_comp C.predecessorSubgroup.subtype continuous_subtype_val hρ) _ _

private def predecessorFunctional (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ u v, ℓ (ρ (C.lift u) v) = (entrywiseCharacter ψ.complex (k + 2) u : ℂ) • ℓ v) :
    (V ⧸ columnRelations C ρ ψ) →ₗ[ℂ] ℂ :=
  (columnRelations C ρ ψ).liftQ ℓ (fullRelations_le_ker _ _ ℓ fun d v => by
    change ℓ (ρ (C.column d) v) = _
    rw [rowCharacter_standard]
    exact hℓ (radicalToUpperUnipotent d) v)

omit [IsTopologicalGroup E] in
private theorem predecessorFunctional_ne_zero (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ u v, ℓ (ρ (C.lift u) v) = (entrywiseCharacter ψ.complex (k + 2) u : ℂ) • ℓ v)
    (hℓ₀ : ℓ ≠ 0) : predecessorFunctional C ρ ψ ℓ hℓ ≠ 0 := by
  intro hz
  apply hℓ₀
  ext v
  exact DFunLike.congr_fun hz ((columnRelations C ρ ψ).mkQ v)

omit [IsTopologicalGroup E] in
private theorem predecessorFunctional_equivariant (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ u v, ℓ (ρ (C.lift u) v) = (entrywiseCharacter ψ.complex (k + 2) u : ℂ) • ℓ v)
    (u : GeneralLinear.upperUnipotent (k + 1) F) (v : V ⧸ columnRelations C ρ ψ) :
    predecessorFunctional C ρ ψ ℓ hℓ (predecessorAction C ρ ψ (C.predecessor.lift u) v) =
      (entrywiseCharacter ψ.complex (k + 1) u : ℂ) • predecessorFunctional C ρ ψ ℓ hℓ v := by
  obtain ⟨v, rfl⟩ := (columnRelations C ρ ψ).mkQ_surjective v
  change ℓ (ρ (C.lift (Whittaker.UpperUnipotentCharacter.successorUnipotent k u)) v) =
    (entrywiseCharacter ψ.complex (k + 1) u : ℂ) • ℓ v
  rw [hℓ, entrywiseCharacter_successor]

omit [IsTopologicalGroup E] in
private theorem exists_row_cutoff (hρ : IsSmooth ρ) (x : V) :
    ∃ M : ℤ, ∀ b : Fin (k + 1) → F,
      b - standardRow k F ∈ latticeBox (fieldData F) (k + 1)
        ((fieldData F).additiveConductor ψ - M) →
      ∃ z : E, ρ z x = x ∧ lastRow (C.linearPart z) = b := by
  obtain ⟨K, hK⟩ := hρ x
  have hop : IsOpenMap (projection : mirabolic (k + 1) F → GeneralLinear (k + 1) F) :=
    isOpenMap_snd.comp radicalLeviHomeomorph.isOpenMap
  have hlin : IsOpenMap C.linearPart := hop.comp C.isOpenMap_proj
  let S := lastRow '' (C.linearPart '' (K : Set E))
  have hS : S ∈ 𝓝 (standardRow k F) :=
    lastRow_image_mem_nhds (hlin _ K.isOpen) ⟨1, K.one_mem, map_one _⟩
  let f : (Fin (k + 1) → F) → (Fin (k + 1) → F) := fun c => c + standardRow k F
  have hf : Continuous f := continuous_id.add continuous_const
  have hpre : f ⁻¹' S ∈ 𝓝 (0 : Fin (k + 1) → F) := by
    apply hf.continuousAt.preimage_mem_nhds
    simpa only [f, zero_add] using hS
  obtain ⟨l, hl⟩ := exists_latticeBox_subset (fieldData F) hpre
  refine ⟨(fieldData F).additiveConductor ψ - l, fun b hb => ?_⟩
  rw [sub_sub_cancel] at hb
  have hb' : b ∈ S := by
    have hb' := hl hb
    change (b - standardRow k F) + standardRow k F ∈ S at hb'
    rwa [sub_add_cancel] at hb'
  obtain ⟨_, ⟨z, hz, rfl⟩, hrow⟩ := hb'
  exact ⟨z, hK ⟨z, hz⟩, hrow⟩

omit [IsTopologicalGroup E] in
private theorem map_column_after_translate (q : V →ₗ[ℂ] Y) (a : Fin (k + 1) → F)
    (hq : ∀ d v, q (ρ (C.column d) v) = (rowCharacter ψ a d : ℂ) • q v)
    (g : E) (d : radical (k + 1) F) (v : V) :
    q (ρ g (ρ (C.column d) v)) =
      (rowCharacter ψ (a ᵥ* (C.linearPart g).val) d : ℂ) • q (ρ g v) := by
  rw [act_conj ρ g (C.column d), C.conj_column, hq, rowCharacter_transform]

omit [IsTopologicalGroup E] in
private theorem testMap_vanish (m : ℕ) (hm : 0 < m) (hmk : m < k + 2)
    (x : V) (hx : TranslatesInCuts (predecessorAction C ρ ψ) C.predecessor
      ((columnRelations C ρ ψ).mkQ x))
    (q : V →ₗ[ℂ] Y) (a : Fin (k + 1) → F)
    (hq : ∀ d v, q (ρ (C.column d) v) = (rowCharacter ψ a d : ℂ) • q v)
    (hqcut : ∀ (u : C.cut m hm hmk) v, q (ρ u.val v) = q v)
    (g z : E) (hzfix : ρ z x = x)
    (hzrow : lastRow (C.linearPart z) = a ᵥ* (C.linearPart g).val) :
    q (ρ g x) = 0 := by
  classical
  by_cases hs : ∀ i : Fin (k + 1), i.val < m → a i = 0
  · have ha : a ≠ 0 := by
      intro ha
      rw [ha, Matrix.zero_vecMul] at hzrow
      exact lastRow_ne_zero _ hzrow
    have hsmall : m < k + 1 := by
      by_contra hm'
      apply ha
      funext i
      exact hs i (lt_of_lt_of_le i.isLt (Nat.le_of_not_gt hm'))
    obtain ⟨A, hArow, hA⟩ := exists_lastRow_of_support a ha hs hsmall
    obtain ⟨h, hh⟩ := C.surjective_proj (levi A)
    have hhlin : C.linearPart h = A := by
      change projection (C.proj h) = A
      rw [hh, projection_levi]
    have hhpar : (C.proj h).val ∈ (twoBlock (k + 2) m hm hmk).parabolic F := by
      rw [hh]
      exact levi_mem_parabolic_of_lower_left_zero hm hmk A hA
    have hinvpar : (C.proj h⁻¹).val ∈ (twoBlock (k + 2) m hm hmk).parabolic F := by
      rw [map_inv]
      exact Subgroup.inv_mem _ hhpar
    have hhg : lastRow (C.linearPart (h * g)) = lastRow (C.linearPart z) := by
      rw [map_mul, lastRow_mul_eq_vecMul, hhlin, hArow, hzrow]
    obtain ⟨d, y, hy⟩ := C.factor_lastRow_stabilizer (h * g * z⁻¹) (by
      rw [map_mul, lastRow_mul_eq_vecMul, hhg, ← lastRow_mul_eq_vecMul,
        ← map_mul, mul_inv_cancel, map_one])
    let p : V →ₗ[ℂ] Y := q.comp (ρ h⁻¹)
    have hrow : a ᵥ* (C.linearPart h⁻¹).val = standardRow k F := by
      rw [← hArow, ← lastRow_mul_eq_vecMul, ← hhlin, ← map_mul, mul_inv_cancel, map_one]
    have hp (d' : radical (k + 1) F) (v : V) :
        p (ρ (C.column d') v) = (rowCharacter ψ (standardRow k F) d' : ℂ) • p v := by
      change q (ρ h⁻¹ (ρ (C.column d') v)) =
        (rowCharacter ψ (standardRow k F) d' : ℂ) • q (ρ h⁻¹ v)
      rw [map_column_after_translate C ρ ψ q a hq, hrow]
    let pQ := (columnRelations C ρ ψ).liftQ p (fullRelations_le_ker _ _ p hp)
    have hkill : cutRelations (predecessorAction C ρ ψ) C.predecessor m hm hsmall ≤
        LinearMap.ker pQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u, v⟩, rfl⟩
      obtain ⟨w, rfl⟩ := (columnRelations C ρ ψ).mkQ_surjective v
      have hu : u.val.val ∈ C.cut m hm hmk := by
        obtain ⟨u', hu', he⟩ := (C.predecessor.mem_cut_iff m hm hsmall _).mp u.property
        rw [← he, C.predecessor_lift_val]
        exact (C.mem_cut_iff m hm hmk _).mpr
          ⟨_, successorUnipotent_mem_twoBlock hm hsmall u' hu', rfl⟩
      have hc := C.conj_mem_cut m hm hmk hinvpar hu
      change pQ (_ - _) = 0
      rw [map_sub, MonoidHom.one_apply, Units.val_one, one_smul]
      change q (ρ h⁻¹ (ρ u.val.val w)) - q (ρ h⁻¹ w) = 0
      rw [act_conj, hqcut ⟨_, hc⟩, sub_self]
    have hzero : p (ρ y.val x) = 0 := LinearMap.mem_ker.mp (hkill (hx m hm hsmall y))
    have he : g = h⁻¹ * (C.column d * y.val) * z := by
      rw [← hy]
      group
    calc
      q (ρ g x) = p (ρ (C.column d) (ρ y.val x)) := by
        rw [he]
        simp only [map_mul, Module.End.mul_apply, hzfix, p, LinearMap.comp_apply]
      _ = 0 := by rw [hp, hzero, smul_zero]
  · push Not at hs
    obtain ⟨i, hi, hai⟩ := hs
    obtain ⟨c, hc, hne⟩ := exists_nontrivial_on_coordinate ψ a hai
    let d := radicalElement c
    have hd : C.column d ∈ C.cut m hm hmk :=
      (C.mem_cut_iff m hm hmk _).mpr ⟨radicalToUpperUnipotent d,
        radicalElement_mem_twoBlock hm hmk c (fun j hj => hc j (by
          rintro rfl
          exact (not_lt_of_ge hj) hi)), rfl⟩
    have he := (hq d (ρ g x)).symm.trans (hqcut ⟨_, hd⟩ (ρ g x))
    exact (smul_eq_zero.mp (show ((rowCharacter ψ a d : ℂ) - 1) • q (ρ g x) = 0 by
      rw [sub_smul, one_smul, he, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private abbrev averageOnBox (hcol : IsSmooth (columnAction C ρ)) (M : ℤ) : V →ₗ[ℂ] V :=
  columnAverage (columnAction C ρ) hcol (rowCharacter ψ (standardRow k F))
    (isOpen_ker_coordinateCharacter (fieldData F) ψ k (standardRow k F))
    (radicalBox (fieldData F) k M) (isCompact_radicalBox (fieldData F) k M)

omit [IsTopologicalGroup E] in
private theorem exists_whittakerColumnAverage (hρ : IsSmooth ρ) (x : V) :
    ∃ y : V, (∀ ℓ, IsWhittakerForm C ρ ψ ℓ → ℓ y = ℓ x) ∧
      ∀ g : E, ∃ (a : ℂ) (p : C.predecessorSubgroup),
        ∀ ℓ, IsWhittakerForm C ρ ψ ℓ → ℓ (ρ g y) = a • ℓ (ρ p.val x) := by
  obtain ⟨M, hM⟩ := exists_row_cutoff C ρ ψ hρ x
  have hcol : IsSmooth (columnAction C ρ) := isSmooth_comp C.column C.continuous_column hρ
  let y := averageOnBox C ρ ψ hcol M x
  have hcolumn (ℓ : Module.Dual ℂ V) (hℓ : IsWhittakerForm C ρ ψ ℓ)
      (d : radical (k + 1) F) (v : V) :
      ℓ (ρ (C.column d) v) = (rowCharacter ψ (standardRow k F) d : ℂ) • ℓ v := by
    rw [rowCharacter_standard]
    exact hℓ (radicalToUpperUnipotent d) v
  refine ⟨y, fun ℓ hℓ => map_columnAverage _ _ _ _ _ _ ℓ x (fun d _ => hcolumn ℓ hℓ d x), ?_⟩
  intro g
  let b := lastRow (C.linearPart g)
  have htranslate (ℓ : Module.Dual ℂ V) (hℓ : IsWhittakerForm C ρ ψ ℓ)
      (d : radical (k + 1) F) (v : V) :
      (ℓ.comp (ρ g)) (columnAction C ρ d v) =
        (rowCharacter ψ b d : ℂ) • (ℓ.comp (ρ g)) v := by
    have h := map_column_after_translate C ρ ψ ℓ (standardRow k F) (hcolumn ℓ hℓ) g d v
    rwa [← lastRow_mul_eq_vecMul, one_mul] at h
  by_cases hb : b - standardRow k F ∈ latticeBox (fieldData F) (k + 1)
      ((fieldData F).additiveConductor ψ - M)
  · obtain ⟨z, hzfix, hzrow⟩ := hM b hb
    have hrow : lastRow (C.linearPart (g * z⁻¹)) = standardRow k F := by
      rw [map_mul, map_inv, lastRow_mul_eq_vecMul, show lastRow (C.linearPart g) =
        lastRow (C.linearPart z) from hzrow.symm, ← lastRow_mul_eq_vecMul, mul_inv_cancel]
    obtain ⟨d, p, hp⟩ := C.factor_lastRow_stabilizer _ hrow
    have hg : g = C.column d * p.val * z := calc
      g = (g * z⁻¹) * z := by group
      _ = _ := by rw [hp]
    refine ⟨rowCharacter ψ (standardRow k F) d, p, fun ℓ hℓ => ?_⟩
    have havg : (ℓ.comp (ρ g)) y = (ℓ.comp (ρ g)) x :=
      map_columnAverage _ _ _ _ _ _ (ℓ.comp (ρ g)) x (fun e he => by
        have hchar : rowCharacter ψ b e = rowCharacter ψ (standardRow k F) e :=
          coordinateCharacter_eq_of_sub_mem (fieldData F) ψ k hb e he
        rw [htranslate ℓ hℓ, hchar])
    change ℓ (ρ g y) = ℓ (ρ g x) at havg
    rw [havg, hg, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hzfix,
      hcolumn ℓ hℓ]
  · obtain ⟨d, hd, hne⟩ := exists_character_ne_on_box ψ b (standardRow k F) M hb
    refine ⟨0, 1, fun ℓ hℓ => ?_⟩
    rw [zero_smul]
    exact map_columnAverage_eq_zero _ _ _ _ _ _ (ℓ.comp (ρ g)) x (htranslate ℓ hℓ) hd hne

omit [IsTopologicalGroup E] in
private theorem average_translate_mem_cut (hcol : IsSmooth (columnAction C ρ)) (M : ℤ)
    (x : V) (hx : TranslatesInCuts (predecessorAction C ρ ψ) C.predecessor
      ((columnRelations C ρ ψ).mkQ x))
    (hM : ∀ b : Fin (k + 1) → F,
      b - standardRow k F ∈ latticeBox (fieldData F) (k + 1)
        ((fieldData F).additiveConductor ψ - M) →
      ∃ z : E, ρ z x = x ∧ lastRow (C.linearPart z) = b)
    (m : ℕ) (hm : 0 < m) (hmk : m < k + 2) (g : E) :
    ρ g (averageOnBox C ρ ψ hcol M x) ∈ cutRelations ρ C m hm hmk := by
  let R := cutRelations ρ C m hm hmk
  let τ := Representation.quotient (columnAction C ρ) R (cutRelations_stable C ρ m hm hmk)
  have hτ : IsSmooth τ := isSmooth_quotient _ hcol _ _
  apply (Submodule.Quotient.mk_eq_zero R).mp
  refine eq_zero_of_forall_mem_fullRelations (fieldData F) ψ k τ _ hτ ?_
  intro a
  let aF : Fin (k + 1) → F := a
  let Q := fullRelations τ (rowCharacter ψ aF)
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  let q := Q.mkQ.comp R.mkQ
  change q (ρ g (averageOnBox C ρ ψ hcol M x)) = 0
  have hqa (d : radical (k + 1) F) (v : V) :
      q (ρ (C.column d) v) = (rowCharacter ψ aF d : ℂ) • q v := by
    change Q.mkQ (τ d (R.mkQ v)) = (rowCharacter ψ aF d : ℂ) • Q.mkQ (R.mkQ v)
    exact mk_apply_subgroup τ ⊤ ((rowCharacter ψ aF).comp (⊤ : Subgroup _).subtype)
      ⟨d, Subgroup.mem_top d⟩ (R.mkQ v)
  have hqcut (u : C.cut m hm hmk) (v : V) : q (ρ u.val v) = q v := by
    apply congrArg Q.mkQ
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using
      mk_apply_subgroup ρ (C.cut m hm hmk) 1 u v
  let p := q.comp (ρ g)
  let b := aF ᵥ* (C.linearPart g).val
  have hp (d : radical (k + 1) F) (v : V) :
      p (ρ (C.column d) v) = (rowCharacter ψ b d : ℂ) • p v :=
    map_column_after_translate C ρ ψ q aF hqa g d v
  change p (averageOnBox C ρ ψ hcol M x) = 0
  by_cases hb : b - standardRow k F ∈ latticeBox (fieldData F) (k + 1)
      ((fieldData F).additiveConductor ψ - M)
  · obtain ⟨z, hzfix, hzrow⟩ := hM b hb
    have he (d : radical (k + 1) F) (hd : d ∈ radicalBox (fieldData F) k M) :
        rowCharacter ψ b d = rowCharacter ψ (standardRow k F) d :=
      coordinateCharacter_eq_of_sub_mem (fieldData F) ψ k hb d hd
    have havg : p (averageOnBox C ρ ψ hcol M x) = p x :=
      map_columnAverage _ _ _ _ _ _ p x (fun d hd => by
        change p (ρ (C.column d) x) = _
        rw [hp, he d hd])
    rw [havg]
    exact testMap_vanish C ρ ψ m hm hmk x hx q aF hqa hqcut g z hzfix hzrow
  · obtain ⟨d, hd, hne⟩ := exists_character_ne_on_box ψ b (standardRow k F) M hb
    exact map_columnAverage_eq_zero _ _ _ _ _ _ p x hp hd hne

end Actions

/-- Preserve the Whittaker evaluations of a vector and make every mirabolic translate
proportional under those evaluations. The scalar for a translate is independent of the
Whittaker form. -/
theorem exists_whittakerOrbitVector {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F) (r : ℕ) :
    ∀ {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      {V : Type v} [AddCommGroup V] [Module ℂ V]
      (C : Cover F r E) (ρ : Representation ℂ E V) (_ : IsSmooth ρ),
      (∀ g, C.proj g = 1 → ∃ a : ℂ, ∀ v, ρ g v = a • v) →
      ∀ x : V, ∃ y : V, (∀ ℓ, IsWhittakerForm C ρ ψ ℓ → ℓ y = ℓ x) ∧
        ∀ g : E, ∃ a : ℂ, ∀ ℓ, IsWhittakerForm C ρ ψ ℓ → ℓ (ρ g y) = a • ℓ x := by
  induction r with
  | zero =>
    intro E _ _ _ V _ _ C ρ _ hscalar x
    refine ⟨x, fun _ _ => rfl, fun g => ?_⟩
    obtain ⟨a, ha⟩ := hscalar g (rankOne_eq_one _)
    exact ⟨a, fun ℓ _ => by rw [ha, map_smul]⟩
  | succ k ih =>
    intro E _ _ _ V _ _ C ρ hρ hscalar x
    let ρ' := ρ.comp C.predecessorSubgroup.subtype
    have hρ' : IsSmooth ρ' := isSmooth_comp C.predecessorSubgroup.subtype continuous_subtype_val hρ
    have hscalar' (g : C.predecessorSubgroup) (hg : C.predecessor.proj g = 1) :
        ∃ a : ℂ, ∀ v, ρ' g v = a • v := by
      apply hscalar g.val
      rw [← C.successor_predecessor_proj, hg, map_one]
    have hpredecessor (ℓ : Module.Dual ℂ V) (hℓ : IsWhittakerForm C ρ ψ ℓ) :
        IsWhittakerForm C.predecessor ρ' ψ ℓ := by
      intro u v
      change ℓ (ρ (C.lift (Whittaker.UpperUnipotentCharacter.successorUnipotent k u)) v) =
        (entrywiseCharacter ψ.complex (k + 1) u : ℂ) • ℓ v
      rw [hℓ, entrywiseCharacter_successor]
    obtain ⟨z, hz, htranslate⟩ := ih C.predecessor ρ' hρ' hscalar' x
    obtain ⟨y, hy, hfactor⟩ := exists_whittakerColumnAverage C ρ ψ hρ z
    refine ⟨y, fun ℓ hℓ => (hy ℓ hℓ).trans (hz ℓ (hpredecessor ℓ hℓ)), ?_⟩
    intro g
    obtain ⟨a, p, ha⟩ := hfactor g
    obtain ⟨b, hb⟩ := htranslate p
    refine ⟨a * b, fun ℓ hℓ => ?_⟩
    rw [ha ℓ hℓ, show ρ p.val z = ρ' p z from rfl, hb ℓ (hpredecessor ℓ hℓ), smul_smul]

/-- A smooth action with a nonzero Whittaker form has a vector on which the form is nonzero
and whose translates vanish in the ordinary coinvariants for every proper cut. -/
theorem exists_translatesInCuts {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F) (r : ℕ) :
    ∀ {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      {V : Type v} [AddCommGroup V] [Module ℂ V]
      (C : Cover F r E) (ρ : Representation ℂ E V) (_ : IsSmooth ρ)
      (ℓ : V →ₗ[ℂ] ℂ), ℓ ≠ 0 →
      (∀ u v, ℓ (ρ (C.lift u) v) = (entrywiseCharacter ψ.complex (r + 1) u : ℂ) • ℓ v) →
      ∃ x, ℓ x ≠ 0 ∧ TranslatesInCuts ρ C x := by
  induction r with
  | zero =>
    intro E _ _ _ V _ _ C ρ _ ℓ hℓ₀ _
    obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hℓ₀ (LinearMap.ext h)
    refine ⟨x, hx, fun m hm hm0 g => ?_⟩
    omega
  | succ k ih =>
    intro E _ _ _ V _ _ C ρ hρ ℓ hℓ₀ hℓ
    obtain ⟨x', hℓx, hx⟩ := ih C.predecessor (predecessorAction C ρ ψ)
      (isSmooth_predecessorAction C ρ ψ hρ) (predecessorFunctional C ρ ψ ℓ hℓ)
      (predecessorFunctional_ne_zero C ρ ψ ℓ hℓ hℓ₀)
      (predecessorFunctional_equivariant C ρ ψ ℓ hℓ)
    obtain ⟨x, rfl⟩ := (columnRelations C ρ ψ).mkQ_surjective x'
    obtain ⟨M, hM⟩ := exists_row_cutoff C ρ ψ hρ x
    have hcol : IsSmooth (columnAction C ρ) := isSmooth_comp C.column C.continuous_column hρ
    refine ⟨averageOnBox C ρ ψ hcol M x, ?_,
      fun m hm hmk g => average_translate_mem_cut C ρ ψ hcol M x hx hM m hm hmk g⟩
    have he : ℓ (averageOnBox C ρ ψ hcol M x) = ℓ x :=
      map_columnAverage _ _ _ _ _ _ ℓ x (fun d _ => by
        change ℓ (ρ (C.column d) x) = (rowCharacter ψ (standardRow k F) d : ℂ) • ℓ x
        rw [rowCharacter_standard]
        exact hℓ (radicalToUpperUnipotent d) x)
    rw [he]
    exact hℓx

end Langlands.KazhdanPatterson.MirabolicRank
