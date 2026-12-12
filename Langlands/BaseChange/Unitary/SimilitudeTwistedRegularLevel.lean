import Langlands.BaseChange.Unitary.SimilitudeRootDataLevels
import Langlands.BaseChange.Unitary.SimilitudeNormComparison
import Langlands.BaseChange.Unitary.SimilitudeElementaryCoefficientLevels
import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoefficientValuation
import Langlands.BaseChange.Unitary.LabesseLeviDescent

/-! # Twisted elementary levels at regular points -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

section Twist

variable {G : Type*} [Group G] [TopologicalSpace G] {I N M L : Subgroup G} {t : G}

/-- A twist preserving the opposite radical and all levels of the strict filtration. -/
def twistStrictFiltration (F : Jacquet.StrictIwahoriFiltration I N M L t (MulEquiv.refl G))
    (σ : MulAut G) (hσL : ∀ g, σ g ∈ L ↔ g ∈ L)
    (hs : ∀ j g, σ g ∈ F.level j ↔ g ∈ F.level j) :
    Jacquet.StrictIwahoriFiltration I N M L t σ where
  level := F.level
  level_zero := F.level_zero
  level_le := F.level_le
  normalizes := F.normalizes
  stable := hs
  cofinal := F.cofinal
  factor := F.factor
  upper := F.upper
  lower j l hl := F.lower j (σ.symm l) ⟨(hs j _).mp (by rw [MulEquiv.apply_symm_apply]; exact hl.1),
    (hσL _).mp (by rw [MulEquiv.apply_symm_apply]; exact hl.2)⟩

variable [IsTopologicalGroup G] [T2Space G]

/-- Twisted descent for the transporter follows from ordinary descent at the ordered norm. -/
theorem twistedLevel_of_norm {K J : CompactOpenLevel G} {σ : MulAut G} {d : ℕ}
    (hσ : Continuous σ) (hd : σ ^ d = 1) (hK : ∀ g, σ g ∈ K.subgroup ↔ g ∈ K.subgroup)
    (hM : ∀ g, σ g ∈ M ↔ g ∈ M) (hclosed : IsClosed (M : Set G))
    (hMN : M ≤ Subgroup.normalizer (N : Set G)) (ht : ∀ m ∈ M, m * t = t * m)
    (F : Jacquet.StrictIwahoriFiltration J.subgroup N M L t σ)
    (h : Jacquet.IsElementaryTraceLevel K J N M L t 1)
    (hn : Jacquet.IsElementaryTraceLevel K J N M L (orderedNorm σ d t) 1) :
    Jacquet.IsElementaryTraceLevel K J N M L t σ := by
  refine ⟨h.le, h.levi_eq, h.contraction, ?_, ?_⟩
  · have hc : IsCompact ((J.subgroup ⊓ M : Subgroup G) : Set G) := by
      rw [Subgroup.coe_inf]
      exact J.isCompact.inter_right hclosed
    rw [F.doubleCoset_eq_twistedLeviSaturation hMN J.isCompact hc hσ]
    ext x
    constructor
    · rintro ⟨k, hk, m, hm, rfl⟩
      exact ⟨k, hk, m, hm, by rw [mul_assoc k⁻¹ m t, ht m hm.2, ← mul_assoc]⟩
    · rintro ⟨k, hk, m, hm, rfl⟩
      exact ⟨k, hk, m, hm, by rw [mul_assoc k⁻¹ m t, ht m hm.2, ← mul_assoc]⟩
  · intro k hk m hm m' hm' he
    have hkm : ∀ x ∈ K.subgroup ⊓ M, σ x ∈ K.subgroup ⊓ M :=
      fun x hx => ⟨(hK x).mpr hx.1, (hM x).mpr hx.2⟩
    have hp : ∀ x ∈ M, σ x ∈ M := fun x => (hM x).mpr
    have hi : ∀ x ∈ M, σ⁻¹ x ∈ M := fun x hx => (hM _).mp (by
      change σ (σ.symm x) ∈ M
      rwa [MulEquiv.apply_symm_apply])
    refine hn.transporter k hk _ (orderedNorm_mem σ hkm d hm) _ (orderedNorm_mem σ hkm d hm') ?_
    rw [mul_assoc k⁻¹ m t] at he
    have e := congrArg (orderedNorm σ d) he
    rw [orderedNorm_twistedConj, hd, MulAut.one_apply,
      orderedNorm_mul_central σ hp hi ht d hm.2, orderedNorm_mul_central σ hp hi ht d hm'.2] at e
    rw [MulAut.one_apply, mul_assoc k⁻¹ (orderedNorm σ d m) _]
    exact e

end Twist

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (D : UnramifiedSimilitudeDatum F (r + 1))

theorem action_mem_regularFiltration_iff (j : ℕ) (g : D.upper.G) :
    D.action g ∈ D.upper.regularFiltration j ↔ g ∈ D.upper.regularFiltration j := by
  cases j with
  | zero =>
    rw [D.upper.regularFiltration_zero, D.upper.mem_regularLevel_iff, D.upper.mem_regularLevel_iff]
    have h := D.action_mem_diagonalCongruence_iff g
    rw [D.upper.mem_diagonalCongruence, D.upper.mem_diagonalCongruence] at h
    exact h
  | succ j =>
    change D.action g ∈ D.upper.principalLevel (j+1) ↔ g ∈ D.upper.principalLevel (j+1)
    rw [D.upper.mem_principalLevel_iff, D.upper.mem_principalLevel_iff]
    have h := D.action_mem_principalLevel_iff (j+1) g
    rw [D.upper.mem_principalLevel, D.upper.mem_principalLevel] at h
    exact h

private theorem valuation_lt_map {k l : Type*} [Field k] [Field l]
    [TopologicalSpace k] [TopologicalSpace l] [ValuativeRel k] [ValuativeRel l]
    [IsNonarchimedeanLocalField k] [IsNonarchimedeanLocalField l]
    (f : k →+* l) (hf : Continuous f) {x y : k}
    (h : ValuativeRel.valuation k x < ValuativeRel.valuation k y) :
    ValuativeRel.valuation l (f x) < ValuativeRel.valuation l (f y) := by
  have hy : y ≠ 0 := by intro e; rw [e, map_zero] at h; exact (not_lt_of_ge zero_le) h
  have hxy : ValuativeRel.valuation k (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  have he := (hf.tendsto 0).comp ((LocalField.valuation_lt_one_iff_tendsto_pow _).mp hxy)
  have hm : ValuativeRel.valuation l (f (x / y)) < 1 := by
    apply (LocalField.valuation_lt_one_iff_tendsto_pow _).mpr
    simpa only [Function.comp_def, map_pow, map_zero] using he
  rwa [map_div₀, map_div₀, div_lt_one₀ (show 0 < ValuativeRel.valuation l (f y) from
    pos_of_ne_zero ((map_ne_zero _).mpr ((map_ne_zero_iff f f.injective).mpr hy)))] at hm

theorem isRegularFor_norm {E : D.upper.unitary.W → Fin (r+1) → Fin (r+1) → Prop}
    {P : Option (StandardLeviShape D.base.unitary)}
    (hE : ∀ w i j, E w i j → D.base.blockEntries P (D.componentSource w) i j)
    {t : D.upper.T} (ht : D.base.IsRegularFor (D.base.blockEntries P) (D.torusNorm t).val) :
    D.upper.IsRegularFor E (D.norm t.val) := by
  rw [← D.baseChange_torusNorm]
  intro w i j he hij
  change ValuativeRel.valuation _ ((D.upper.toPi (D.baseChange _) w).val i i) <
    ValuativeRel.valuation _ ((D.upper.toPi (D.baseChange _) w).val j j)
  rw [D.toPi_baseChange_apply, D.toPi_baseChange_apply]
  let := (D.base.unitary.localData (D.componentSource w)).valuativeRel
  let := (D.base.unitary.localData (D.componentSource w)).localField
  let := (D.upper.unitary.localData w).valuativeRel
  let := (D.upper.unitary.localData w).localField
  exact valuation_lt_map _ (D.continuous_componentExtend w)
    (ht _ _ _ (hE w i j he) hij)

set_option maxHeartbeats 800000 in
theorem twistedLevel {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {ι : G →* D.upper.G} (hι : Topology.IsClosedEmbedding ι)
    {E : D.upper.unitary.W → Fin (r+1) → Fin (r+1) → Prop}
    (hE : D.upper.IsEntrySupported ι E) (hsymm : ∀ w i j, E w i j → E w j i)
    (hfac : D.upper.IsFactorClosed ι) (K : CompactOpenLevel G)
    (hK : K.subgroup = D.upper.K.subgroup.comap ι)
    (σ : MulAut G) (hσ : ∀ g, ι (σ g) = D.action (ι g))
    (hper : σ ^ D.degree = 1) {t : G} (ht : ι t ∈ D.upper.T)
    (hreg : D.upper.IsRegularFor E (ι t)) (hn : D.upper.IsRegularFor E (D.norm (ι t))) :
    Jacquet.IsElementaryTraceLevel K (D.upper.regularCompactOpenLevel hι)
      (D.upper.N.comap ι) (D.upper.T.comap ι) (D.upper.oppositeRadical.comap ι) t σ := by
  have hc : Continuous σ := hι.isEmbedding.continuous_iff.mpr (by
    rw [show ι ∘ σ = D.action ∘ ι from funext hσ]
    exact D.continuous_action.comp hι.continuous)
  have hL : ∀ g, σ g ∈ D.upper.oppositeRadical.comap ι ↔ g ∈ D.upper.oppositeRadical.comap ι :=
    fun g => by rw [Subgroup.mem_comap, hσ, D.action_mem_oppositeRadical_iff]; rfl
  have hM : ∀ g, σ g ∈ D.upper.T.comap ι ↔ g ∈ D.upper.T.comap ι :=
    fun g => by rw [Subgroup.mem_comap, hσ, D.action_mem_T_iff]; rfl
  have hMN : D.upper.T.comap ι ≤ Subgroup.normalizer (D.upper.N.comap ι : Set G) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro x
    simp only [Subgroup.mem_comap, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp (D.upper.principalSeriesBorel.borel.normalizes hm) (ι x)
  have hnorm : ι (orderedNorm σ D.degree t) = D.norm (ι t) :=
    orderedNorm_hom ι σ D.action hσ D.degree t
  have hT : ι (orderedNorm σ D.degree t) ∈ D.upper.T := by
    rw [hnorm]
    exact orderedNorm_mem D.action (fun g => (D.action_mem_T_iff g).mpr) D.degree ht
  refine twistedLevel_of_norm hc hper ?_ hM
    (D.upper.principalSeriesBorel.borel.closed_M.preimage hι.continuous) hMN ?_
    (twistStrictFiltration (D.upper.strictIwahoriFiltration hι hE hsymm hfac ht hreg) σ hL ?_)
    (D.upper.isElementaryTraceLevel hι hE hsymm hfac K hK ht hreg)
    (D.upper.isElementaryTraceLevel hι hE hsymm hfac K hK hT (hnorm.symm ▸ hn))
  · intro g
    rw [hK, Subgroup.mem_comap, hσ, D.action_mem_hyperspecial_iff]
    rfl
  · intro m hm
    apply hι.injective
    rw [map_mul, map_mul]
    exact D.upper.torus_commute ⟨_, hm⟩ ⟨_, ht⟩
  · intro j g
    change ι (σ g) ∈ D.upper.regularFiltration j ↔ ι g ∈ D.upper.regularFiltration j
    rw [hσ, D.action_mem_regularFiltration_iff]

open PrincipalSeries

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

/-- Regular points with regular norm admit a stable twisted elementary level. -/
theorem exists_twistedElementaryTraceLevel
    {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}
    {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (t : D.upper.principalSeriesBorel.borel.M) (ht : IsRegularTorusPoint R t)
    (hn : IsRegularTorusPoint R₀ (D.normComparison.norm t)) :
    ∃ (J : CompactOpenLevel D.upper.G) (L : Subgroup D.upper.G),
      Jacquet.IsElementaryTraceLevel D.upper.K J D.upper.N D.upper.T L t D.action ∧
      (∀ g, D.action g ∈ J.subgroup ↔ g ∈ J.subgroup) ∧
      (∀ g, D.action g ∈ L ↔ g ∈ L) := by
  have hr : D.upper.IsRegularFor (fun _ _ _ => True) t.val :=
    SimilitudeModel.IsRegularFor.mono D.upper (fun w i j _ => D.upper.blockEntries_none w i j)
      (D.upper.isRegularFor_of_hasMatrixRootData hR (fun _ hk => hk) ht)
  have hnr : D.upper.IsRegularFor (fun _ _ _ => True) (D.norm t.val) :=
    D.isRegularFor_norm (P := none) (t := t) (fun w i j _ => D.base.blockEntries_none _ i j)
      (D.base.isRegularFor_of_hasMatrixRootData hR₀ (fun _ hk => hk) hn)
  have h := D.twistedLevel (ι := MonoidHom.id D.upper.G) (E := fun _ _ _ => True)
    Topology.IsClosedEmbedding.id (fun _ _ _ _ _ h => absurd trivial h)
    (fun _ _ _ _ => trivial) (fun _ l m u _ _ _ _ => ⟨⟨l,rfl⟩, ⟨m,rfl⟩, ⟨u,rfl⟩⟩)
    D.upper.K (Subgroup.comap_id _).symm D.action (fun _ => rfl) D.action_period
    (t := t.val) t.property hr hnr
  refine ⟨D.upper.regularCompactOpenLevel (ι := MonoidHom.id D.upper.G) Topology.IsClosedEmbedding.id,
    D.upper.oppositeRadical, ?_, D.action_mem_regularFiltration_iff 0,
    D.action_mem_oppositeRadical_iff⟩
  simpa only [Subgroup.comap_id] using h

set_option maxHeartbeats 2400000 in
/-- The same construction in the scalar extension of a standard Levi. -/
theorem exists_twistedElementaryTraceLevel_standardLevi
    (P : StandardLeviShape D.base.unitary) (Q : StandardLeviShape D.upper.unitary)
    (hQ : Q = D.extendStandardLeviShape P)
    {T : TorusCoordinates (D.upper.standardLeviPrincipalSeriesBorel Q)} {R : RootData T}
    {T₀ : TorusCoordinates (D.base.standardLeviPrincipalSeriesBorel P)} {R₀ : RootData T₀}
    (hR : D.upper.HasMatrixRootData T R (D.upper.standardLeviTorusInclusion Q) (some Q))
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (D.base.standardLeviTorusInclusion P) (some P))
    (t : (D.upper.standardLeviPrincipalSeriesBorel Q).borel.M) (ht : IsRegularTorusPoint R t)
    (hn : IsRegularTorusPoint R₀ ((D.leviNormComparison P Q hQ).norm t)) :
    let B := D.upper.standardLeviPrincipalSeriesBorel Q
    let σ := (D.leviCyclicBorelActionOf P Q hQ).automorphism
    ∃ (J : CompactOpenLevel (D.upper.standardLevi Q)) (L : Subgroup (D.upper.standardLevi Q)),
      Jacquet.IsElementaryTraceLevel B.level J B.borel.U B.borel.M L t σ ∧
      (∀ g, σ g ∈ J.subgroup ↔ g ∈ J.subgroup) ∧ (∀ g, σ g ∈ L ↔ g ∈ L) := by
  let σ := D.leviCyclicBorelActionOf P Q hQ
  have hr : D.upper.IsRegularFor (D.upper.leviEntries Q) t.val.val :=
    SimilitudeModel.IsRegularFor.mono D.upper
      (fun w i j h => (D.upper.blockEntries_some Q w i j).mpr h)
      (D.upper.isRegularFor_of_hasMatrixRootData hR (fun _ hk => hk) ht)
  have he : ∀ w i j, D.upper.leviEntries Q w i j →
      D.base.blockEntries (some P) (D.componentSource w) i j := by
    intro w i j
    rw [hQ]
    exact (D.base.blockEntries_some P _ i j).mpr
  have hnr : D.upper.IsRegularFor (D.upper.leviEntries Q) (D.norm t.val.val) :=
    D.isRegularFor_norm (P := some P) (t := D.upper.standardLeviTorusInclusion Q t) he
      (D.base.isRegularFor_of_hasMatrixRootData hR₀ (fun _ hk => hk) hn)
  have hh := D.twistedLevel (ι := (D.upper.standardLevi Q).subtype) (D.upper.isClosedEmbedding_standardLevi_subtype Q)
    (D.upper.isEntrySupported_standardLevi Q) (D.upper.leviEntries_symm Q)
    (D.upper.isFactorClosed_standardLevi Q) (D.upper.standardLeviPrincipalSeriesBorel Q).level
    rfl σ.automorphism (fun _ => rfl) σ.period
    (t := t.val) t.property hr hnr
  exact ⟨D.upper.regularCompactOpenLevel (D.upper.isClosedEmbedding_standardLevi_subtype Q),
    D.upper.oppositeRadical.comap (D.upper.standardLevi Q).subtype, hh,
    fun g => D.action_mem_regularFiltration_iff 0 g.val,
    fun g => D.action_mem_oppositeRadical_iff g.val⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
