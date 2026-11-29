import Langlands.BaseChange.RegularSigmaLiftTransport
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Induction.SmoothGroupTransport

/-! # σ-discrete series under a change of coefficient rings

A bicontinuous ring isomorphism `b : E' ≃+* E` carrying `σ'` to `σ` pulls a σ-discrete series
of `GL_n(E)` back to a σ'-discrete series of `GL_n(E')`. Temperedness and square-integrability
modulo the center pull back along topological group isomorphisms.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uF' uE' uW uX uV

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear

section Tempered

variable {G : Type uX} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uV} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- Temperedness pulls back along a topological group isomorphism. -/
theorem IsTemperedRep.comp_continuousMulEquiv {ρ : Representation ℂ G W} (e : H ≃ₜ* G)
    (hρ : IsTemperedRep ρ) : IsTemperedRep (ρ.comp e.toMonoidHom) := by
  let _ : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  have _ : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
  let _ : MeasurableSpace (H ⧸ Subgroup.center H) := borel _
  have _ : BorelSpace (H ⧸ Subgroup.center H) := ⟨rfl⟩
  intro μ _
  have _ : (μ.map (centralQuotientCongr e)).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map μ (centralQuotientCongr e)
  exact isTemperedModCenter_comp_continuousMulEquiv ρ e μ (hρ _)

end Tempered

section Surjective

/-- An isomorphism of the pullbacks of two representations along a surjective homomorphism is
an isomorphism of the two representations, with the same linear map. -/
def equivOfCompSurjective {G : Type uX} {H : Type uV} [Group G] [Group H]
    {V : Type uW} {X : Type uE} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ H V} {ρ' : Representation ℂ H X} (f : G →* H)
    (hf : Function.Surjective f) (e : Representation.Equiv (ρ.comp f) (ρ'.comp f)) :
    ρ.Equiv ρ' :=
  Representation.Equiv.mk e.toLinearEquiv fun h => by
    obtain ⟨g, rfl⟩ := hf h
    ext v
    exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v

end Surjective

section Levi

variable {E' : Type uE'} [CommRing E'] [TopologicalSpace E']
  {E : Type uE} [CommRing E] [TopologicalSpace E]

/-- The entrywise isomorphism of the Levi products of a block shape induced by a
bicontinuous ring isomorphism. -/
def leviRingEquiv (b : E' ≃+* E) (hb : Continuous b) (hb' : Continuous b.symm) {n : ℕ}
    (B : BlockShape n) : B.Levi E' ≃ₜ* B.Levi E where
  toMulEquiv := MulEquiv.piCongrRight fun i =>
    (generalLinearRingEquiv (n := B.size i) b hb hb').toMulEquiv
  continuous_toFun := continuous_pi fun i =>
    (map_continuous (generalLinearRingEquiv (n := B.size i) b hb hb')).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    (generalLinearRingEquiv (n := B.size i) b hb hb').symm.continuous.comp (continuous_apply i)

@[simp]
theorem leviRingEquiv_apply_apply (b : E' ≃+* E) (hb : Continuous b) (hb' : Continuous b.symm)
    {n : ℕ} (B : BlockShape n) (m : B.Levi E') (i : Fin B.length) (x y : Fin (B.size i)) :
    leviRingEquiv b hb hb' B m i x y = b (m i x y) := rfl

@[simp]
theorem leviRingEquiv_symm_apply_apply (b : E' ≃+* E) (hb : Continuous b)
    (hb' : Continuous b.symm) {n : ℕ} (B : BlockShape n) (m : B.Levi E) (i : Fin B.length)
    (x y : Fin (B.size i)) :
    (leviRingEquiv b hb hb' B).symm m i x y = b.symm (m i x y) := rfl

/-- The entrywise isomorphism of the standard parabolic subgroups of a block shape. -/
def parabolicRingEquiv (b : E' ≃+* E) (hb : Continuous b) (hb' : Continuous b.symm) {n : ℕ}
    (B : BlockShape n) : B.parabolic E' ≃* B.parabolic E where
  toFun p := ⟨generalLinearRingEquiv b hb hb' p, by
    rw [BlockShape.mem_parabolic_iff]
    intro i j x y hij
    rw [generalLinearRingEquiv_apply_apply, (BlockShape.mem_parabolic_iff _ _ _).1 p.2 i j x y hij,
      map_zero]⟩
  invFun p := ⟨generalLinearRingEquiv b.symm hb' (by simpa only [RingEquiv.symm_symm] using hb) p, by
    rw [BlockShape.mem_parabolic_iff]
    intro i j x y hij
    change b.symm ((p : GeneralLinear n E) (B.index i x) (B.index j y)) = 0
    rw [(BlockShape.mem_parabolic_iff _ _ _).1 p.2 i j x y hij, map_zero]⟩
  left_inv p := by
    apply Subtype.ext
    ext i j
    exact b.symm_apply_apply _
  right_inv p := by
    apply Subtype.ext
    ext i j
    exact b.apply_symm_apply _
  map_mul' p q := Subtype.ext (map_mul (generalLinearRingEquiv (n := n) b hb hb')
    (p : GeneralLinear n E') (q : GeneralLinear n E'))

@[simp]
theorem parabolicRingEquiv_coe (b : E' ≃+* E) (hb : Continuous b) (hb' : Continuous b.symm)
    {n : ℕ} (B : BlockShape n) (p : B.parabolic E') :
    (parabolicRingEquiv b hb hb' B p : GeneralLinear n E) = generalLinearRingEquiv b hb hb' p :=
  rfl

/-- The Levi projection commutes with the entrywise isomorphisms. -/
theorem leviRingEquiv_symm_leviProjection (b : E' ≃+* E) (hb : Continuous b)
    (hb' : Continuous b.symm) {n : ℕ} (B : BlockShape n) (p : B.parabolic E') :
    (leviRingEquiv b hb hb' B).symm (B.leviProjection E (parabolicRingEquiv b hb hb' B p)) =
      B.leviProjection E' p := by
  funext i
  ext x y
  rw [leviRingEquiv_symm_apply_apply, BlockShape.leviProjection_apply,
    BlockShape.leviProjection_apply, parabolicRingEquiv_coe, generalLinearRingEquiv_apply_apply,
    b.symm_apply_apply]

end Levi

section SigmaDiscrete

variable {F : Type uF} [Field F] {E : Type uE} [CommRing E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E]
  {F' : Type uF'} [Field F'] {E' : Type uE'} [CommRing E'] [Algebra F' E']
  [TopologicalSpace E'] [IsTopologicalRing E']

omit [IsTopologicalRing E] [IsTopologicalRing E'] in
/-- The entrywise isomorphism of Levi products intertwines the two entrywise actions. -/
theorem leviRingEquiv_symm_leviAut (b : E' ≃+* E) (hb : Continuous b)
    (hb' : Continuous b.symm) {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F'] E'}
    (hσ : ∀ x : E', b (σ' x) = σ (b x)) {n : ℕ} (B : BlockShape n) (m : B.Levi E) :
    (leviRingEquiv b hb hb' B).symm (leviAut σ B m) =
      leviAut σ' B ((leviRingEquiv b hb hb' B).symm m) := by
  funext i
  ext x y
  rw [leviRingEquiv_symm_apply_apply, leviAut_apply, leviAut_apply, entrywiseAut_apply_apply,
    entrywiseAut_apply_apply, leviRingEquiv_symm_apply_apply]
  apply b.injective
  rw [hσ, b.apply_symm_apply, b.apply_symm_apply]

/-- The non-induction clause of a σ-discrete series pulls back along a bicontinuous ring
isomorphism `b : E' ≃+* E` carrying `σ'` to `σ`. -/
theorem isEmpty_equiv_smoothInduced_comp_generalLinearRingEquiv (b : E' ≃+* E)
    (hb : Continuous b) (hb' : Continuous b.symm) {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F'] E'}
    (hσ : ∀ x : E', b (σ' x) = σ (b x)) {n : ℕ} {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear n E) W} (B : BlockShape n)
    (hind : ∀ (X : Type uW) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi E) X),
        IsSmooth Ξ → IsLeviSigmaStable σ B Ξ →
          IsEmpty (τ.Equiv
            (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E)))))
    (X : Type uW) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi E') X)
    (hΞ : IsSmooth Ξ) (hΞσ : IsLeviSigmaStable σ' B Ξ) :
    IsEmpty (Representation.Equiv (τ.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom)
      (Induction.smoothInduced (B.parabolic E') (Ξ.comp (B.leviProjection E')))) := by
  refine ⟨fun e => ?_⟩
  let κ := generalLinearRingEquiv (n := n) b hb hb'
  let lB := leviRingEquiv b hb hb' B
  let Ξ₀ : Representation ℂ (B.Levi E) X := Ξ.comp lB.symm.toMonoidHom
  have hΞ₀ : IsSmooth Ξ₀ := isSmooth_comp lB.symm.toMonoidHom lB.symm.continuous hΞ
  have hΞ₀σ : IsLeviSigmaStable σ B Ξ₀ := by
    obtain ⟨eΞ⟩ := hΞσ
    have heq : (Ξ.comp (leviAut σ' B).toMonoidHom).comp lB.symm.toMonoidHom =
        Ξ₀.comp (leviAut σ B).toMonoidHom := by
      apply MonoidHom.ext
      intro m
      change Ξ (leviAut σ' B (lB.symm m)) = Ξ (lB.symm (leviAut σ B m))
      rw [leviRingEquiv_symm_leviAut b hb hb' hσ B m]
    exact ⟨(CuspidalSupport.equivComp eΞ lB.symm.toMonoidHom).trans
      (Representation.Equiv.mk (LinearEquiv.refl ℂ X) fun g => by rw [heq]; rfl)⟩
  have hστ : ∀ q : B.parabolic E',
      (Ξ₀.comp (B.leviProjection E)) (parabolicRingEquiv b hb hb' B q) =
        (Ξ.comp (B.leviProjection E')) q := by
    intro q
    change Ξ (lB.symm (B.leviProjection E (parabolicRingEquiv b hb hb' B q))) =
      Ξ (B.leviProjection E' q)
    rw [leviRingEquiv_symm_leviProjection]
  let eInd := Induction.precomposeSmoothInducedGroupEquiv κ (parabolicRingEquiv b hb hb' B)
    (fun _ => rfl) hστ
  have e₃ : τ.Equiv (Induction.smoothInduced (B.parabolic E) (Ξ₀.comp (B.leviProjection E))) :=
    equivOfCompSurjective κ.toMonoidHom κ.surjective (e.trans eInd.symm)
  exact (hind X Ξ₀ hΞ₀ hΞ₀σ).false e₃

/-- A σ-discrete series of `GL_n(E)` pulls back along a bicontinuous ring isomorphism
`b : E' ≃+* E` carrying `σ'` to `σ` to a σ'-discrete series of `GL_n(E')`. -/
theorem IsSigmaDiscreteSeries.comp_generalLinearRingEquiv (b : E' ≃+* E) (hb : Continuous b)
    (hb' : Continuous b.symm) {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F'] E'}
    (hσ : ∀ x : E', b (σ' x) = σ (b x)) {n : ℕ} {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear n E) W} (h : IsSigmaDiscreteSeries σ n τ) :
    IsSigmaDiscreteSeries σ' n (τ.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom) := by
  obtain ⟨hadm, hirr, htemp, ⟨A⟩, hind⟩ := h
  exact ⟨isAdmissible_comp_continuousMulEquiv τ _ hadm,
    (isIrreducible_comp_continuousMulEquiv_iff τ _).2 hirr,
    htemp.comp_continuousMulEquiv _, ⟨A.pullbackCrossBaseRingEquiv b hb hb' hσ⟩,
    fun B hB X _ _ Ξ hΞ hΞσ => isEmpty_equiv_smoothInduced_comp_generalLinearRingEquiv b hb hb' hσ
      B (hind B hB) X Ξ hΞ hΞσ⟩

end SigmaDiscrete

section SquareIntegrable

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {F' : Type uF'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Square-integrability modulo the center pulls back along a topological group isomorphism
`GL_n(F') ≃ GL_n(F)`. -/
theorem isSquareIntegrable_comp_continuousMulEquiv {π : Representation ℂ (GeneralLinear n F) V}
    (κ : GeneralLinear n F' ≃ₜ* GeneralLinear n F)
    (hπ : JacquetLanglands.IsSquareIntegrable π) :
    JacquetLanglands.IsSquareIntegrable (π.comp κ.toMonoidHom) := by
  let _ := JacquetLanglands.centralQuotientMeasurableSpace F n
  have _ := JacquetLanglands.centralQuotientBorelSpace F n
  let _ := JacquetLanglands.centralQuotientMeasurableSpace F' n
  have _ := JacquetLanglands.centralQuotientBorelSpace F' n
  intro μ _
  have _ : (μ.map (centralQuotientCongr κ)).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map μ (centralQuotientCongr κ)
  exact isSquareIntegrableModCenter_comp_continuousMulEquiv π κ μ (hπ _)

end SquareIntegrable

end Langlands.BaseChange
