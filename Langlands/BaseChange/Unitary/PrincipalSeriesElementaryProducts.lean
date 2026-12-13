import Langlands.BaseChange.Unitary.PrincipalSeriesRadicalSupport
import Langlands.BaseChange.Unitary.PrincipalSeriesFixedField

/-! # Product decompositions for elementary reflections

See `PrincipalSeriesElementaryProducts.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries.BorelData

theorem factorsRadical_of_coordinate {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] {B : BorelData G}
    {L : Type*} [AddCommGroup L] [TopologicalSpace L] {O : Set L}
    (s : B.WeylRepresentative) (e : L ≃ₜ B.intertwiningRadical s) (κ : G → L)
    (hκe : ∀ a, κ (e a) = a)
    (hκmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, κ (u * v) = κ u + κ v)
    (hκker : ∀ u ∈ B.borel.U, κ u = 0 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)
    (hκc : Continuous κ)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ O)
    (hκK : ∀ u ∈ B.borel.U, u ∈ B.level.subgroup → κ u ∈ O) : FactorsRadical s := by
  intro n n' hn hsub hsub'
  exact ⟨stepProductEquiv s e κ hκe hκmul hκker hκc hn hsub hsub', fun _ => rfl,
    stepProductEquiv_mem_level s e κ hκe hκmul hκker heK hκK hκc hn hsub hsub'⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {x y s : B.WeylRepresentative}

/-- The factorization homeomorphism supplied by a radical product. -/
def HasRadicalProduct.equiv (h : HasRadicalProduct x y s) :
    B.intertwiningRadical y × B.intertwiningRadical s ≃ₜ B.intertwiningRadical x :=
  h.choose

theorem HasRadicalProduct.equiv_apply (h : HasRadicalProduct x y s)
    (p : B.intertwiningRadical y × B.intertwiningRadical s) :
    (h.equiv p : G) = (s.element : G) * p.1 * (s.element : G)⁻¹ * p.2 := h.choose_spec.1 p

theorem HasRadicalProduct.equiv_mem_level (h : HasRadicalProduct x y s)
    (p : B.intertwiningRadical y × B.intertwiningRadical s) :
    (h.equiv p : G) ∈ B.level.subgroup ↔
      ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup) := h.choose_spec.2 p

end PrincipalSeries.BorelData

namespace SimilitudeModel

open GeneralLinear PrincipalSeries.BorelData ValuativeRel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n) [LinearOrder C.unitary.W]
  {p q : Fin n}

theorem factorsRadical_splitRep (w : C.unitary.PairedIndex) (hpq : q.val = p.val + 1) :
    FactorsRadical (C.splitRep w (p := p) (q := q)) := by
  refine factorsRadical_of_coordinate (O := (valuation (C.unitary.B w)).integer)
    (C.splitRep w) (C.splitParam w hpq) (fun g : C.G => (C.toPi g w).val p q)
    (fun a => ?_) (fun _ hu _ hv => C.splitCoordinate_mul w hpq hu hv)
    (fun _ hu => C.splitCoordinate_eq_zero_iff w hpq hu) (C.continuous_splitCoordinate w)
    (fun a => C.splitEmbedding_upperRoot_mem_K_iff w hpq a) ?_
  · rw [splitParam_apply, splitCoordinate_splitEmbedding, upperRoot_val]
    rfl
  · intro u _ hu
    exact ((mem_integralMatrices_iff _).mp ((C.mem_K_iff_integralMatrices u).mp hu w)).1 p q

theorem factorsRadical_inertRep (w : C.unitary.FixedIndex) (hpq : q.val = p.val + 1)
    (hq : q < q.rev) : FactorsRadical (C.inertRep w hpq hq) := by
  refine factorsRadical_of_coordinate (O := (valuation (C.unitary.B w)).integer)
    (C.inertRep w hpq hq) (C.inertParam w hpq hq) (fun g : C.G => (C.toPi g w).val p q)
    (fun a => ?_) (fun _ hu _ hv => C.inertCoordinate_mul w hpq hu hv)
    (fun _ hu => C.inertCoordinate_eq_zero_iff w hpq hq hu) (C.continuous_coordinate w p q)
    (fun a => C.inertEmbedding_upperRoot_mem_K_iff w hpq hq a) ?_
  · rw [inertParam_apply, inertCoordinate_inertEmbedding, upperRoot_val]
    rfl
  · intro u _ hu
    exact ((mem_integralMatrices_iff _).mp ((C.mem_K_iff_integralMatrices u).mp hu w)).1 p q

variable (w : C.unitary.FixedIndex) {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  (P : UnramifiedFixedFieldParameter (C.unitary.B w) (C.unitary.fixedConj w w.property) L)

include P in
theorem factorsRadical_middleRep_even (hp : p.rev.val = p.val + 1) :
    FactorsRadical (C.middleRep w p) := by
  let Q := P.toFixedFieldParameter
  refine factorsRadical_of_coordinate (O := {a : L | a ∈ (valuation L).integer})
    (C.middleRep w p) (C.middleParam w hp Q) (C.middleCoordinate w Q (p := p))
    (C.middleCoordinate_rootElement w hp Q) (fun _ hu _ hv => C.middleCoordinate_mul w hp Q hu hv)
    (fun _ hu => C.middleCoordinate_eq_zero_iff' w hp Q hu) (C.continuous_middleCoordinate w Q)
    (fun a => by rw [middleParam_apply]; exact C.middleEmbedding_rootElement_mem_K_iff w hp Q a) ?_
  intro u hu hK
  change Q.coord ((C.toPi u w).val p p.rev) ∈ (valuation L).integer
  rw [← Q.root_mem_integer_iff, P.root_coord (C.middleCoordinate_conj w hp hu)]
  exact ((mem_integralMatrices_iff _).mp ((C.mem_K_iff_integralMatrices u).mp hK w)).1 p p.rev

theorem oddRetraction_mem_K (hp : p.rev.val = p.val + 2) {u : C.G}
    (hu : u ∈ C.N) (hK : u ∈ C.K.subgroup) : C.oddRetraction w hp P u ∈ C.K.subgroup := by
  have h := ((mem_integralMatrices_iff _).mp ((C.mem_K_iff_integralMatrices u).mp hK w)).1
  unfold oddRetraction oddHeisenberg
  apply C.oddEmbedding_mem_K w hp
  rw [C.oddCoordinate_heisElement_coe w hp P hu]
  exact upperThree_mem_integralMatrices (h _ _) (h _ _) (h _ _)

include P in
theorem factorsRadical_middleRep_odd (hp : p.rev.val = p.val + 2) :
    FactorsRadical (C.middleRep w p) := by
  intro x y he hsub hsub'
  have hρ := fun (u : C.G) (_ : u ∈ C.N) => C.oddRetraction_mem_intertwiningRadical w hp P u
  refine ⟨stepProductEquivOfRetraction (C.middleRep w p) (C.oddRetraction w hp P) hρ
    (fun _ hu => C.oddRetraction_eq_self w hp P hu)
    (fun _ hu _ hv => C.oddRetraction_mul w hp P hu hv)
    (fun _ hu => C.oddRetraction_eq_one_iff w hp P hu)
    (C.continuous_oddRetraction w hp P) he hsub hsub', fun _ => rfl, ?_⟩
  exact stepProductEquivOfRetraction_mem_level _ _ _ _ _ _
    (fun _ hu hK => C.oddRetraction_mem_K w P hp hu hK) _ he hsub hsub'

variable {C}

theorem IsElementaryEntry.factorsRadical {e : C.MatrixEntry} (he : C.IsElementaryEntry e)
    {τ : C.unitary.W → Equiv.Perm (Fin n)} (hτ : C.IsMirrorFamily τ)
    (hs : τ = C.entryReflectionFamily e) : FactorsRadical (C.permRepresentative hτ) := by
  cases he with
  | split w p q hpq =>
    rw [C.entryReflectionFamily_split] at hs
    subst τ
    exact C.factorsRadical_splitRep w hpq
  | inert w p q hpq hq =>
    rw [C.entryReflectionFamily_inert w hpq hq] at hs
    subst τ
    exact C.factorsRadical_inertRep w hpq hq
  | middle w p hp =>
    rw [C.entryReflectionFamily_middle] at hs
    subst τ
    let T := C.unitary.fixedLocalData w w.property
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    exact C.factorsRadical_middleRep_even w (C.unitary.fixedParameters w w.property) hp
  | odd w p hp =>
    rw [C.entryReflectionFamily_middle] at hs
    subst τ
    let T := C.unitary.fixedLocalData w w.property
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    exact C.factorsRadical_middleRep_odd w (C.unitary.fixedParameters w w.property) hp

end SimilitudeModel

end Langlands.BaseChange.Unitary
