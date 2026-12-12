import Langlands.BaseChange.Unitary.PrincipalSeriesWeightTrace
import Langlands.BaseChange.Unitary.SimilitudeTraceWeightsReduction
import Langlands.Representation.Filtration.SubsingletonProof

/-! # Generalized weights of representations with character factors

See `PrincipalSeriesJacquetWeights.md`.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.BaseChange.Unitary

open Module.End

section CharacterFactors

variable {G : Type*} [Group G] {R : Rep.{u} ℂ G} {ι : Type*} {ψs : ι → G →* ℂˣ} {S : Set ι}

/-- A representation with a filtration whose graded pieces are characters has no generalized
weights other than these characters: a nonzero vector of a weight space projects to a nonzero
vector of the first graded piece that it reaches, where the torus acts by a character. -/
theorem HasCharacterFactors.exists_eq_of_weightSpace_ne_bot (h : HasCharacterFactors R ψs S)
    (ψ : G → ℂ) (hW : weightSpace R.ρ ψ ≠ ⊥) : ∃ j ∈ S, ∀ t, ψ t = (ψs j t : ℂ) := by
  classical
  obtain ⟨m, e, s, he⟩ := h
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hex : ∃ k, ∃ hk : k < m + 1, x ∈ s.subrepresentation ⟨k, hk⟩ :=
    ⟨m, Nat.lt_succ_self m, by
      rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl,
        s.subrepresentation_last]
      trivial⟩
  let k₀ := Nat.find hex
  obtain ⟨hk₀, hxk₀⟩ := Nat.find_spec hex
  have hk₀0 : k₀ ≠ 0 := by
    intro h0
    have hx := hxk₀
    rw [show (⟨k₀, hk₀⟩ : Fin (m + 1)) = 0 from Fin.ext h0, s.subrepresentation_zero] at hx
    exact hx0 ((Submodule.mem_bot ℂ).mp hx)
  obtain ⟨i, hi⟩ : ∃ i, k₀ = i + 1 := ⟨k₀ - 1, by omega⟩
  have him : i < m := by omega
  let ii : Fin m := ⟨i, him⟩
  have hxsucc : x ∈ s.subrepresentation ii.succ := by
    have := hxk₀
    rwa [show (⟨k₀, hk₀⟩ : Fin (m + 1)) = ii.succ from Fin.ext (by simp [ii, hi])] at this
  have hxcast : x ∉ s.subrepresentation ii.castSucc := by
    intro hmem
    have hle : k₀ ≤ i := Nat.find_min' hex ⟨by omega, by
      simpa [ii] using hmem⟩
    omega
  refine ⟨(e ii).val, (e ii).property, fun t => ?_⟩
  obtain ⟨E⟩ := he ii
  have hgr (z : s.gradedRepresentation ii) :
      (s.gradedRepresentation ii).ρ t z = ((ψs (e ii).val t : ℂˣ) : ℂ) • z := by
    have h1 := LinearMap.congr_fun (E.isIntertwining' t) z
    change E ((s.gradedRepresentation ii).ρ t z) = ((ψs (e ii).val t : ℂˣ) : ℂ) • E z at h1
    have h2 : E.toLinearEquiv.symm (E.toLinearEquiv ((s.gradedRepresentation ii).ρ t z)) =
        E.toLinearEquiv.symm (((ψs (e ii).val t : ℂˣ) : ℂ) • E.toLinearEquiv z) :=
      congrArg _ h1
    rwa [map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h2
  let F := s.subrepresentation ii.succ
  let π := (s.gradedProjection ii).hom
  let c : ℂ := ((ψs (e ii).val t : ℂˣ) : ℂ) - ψ t
  have hinv : ∀ y ∈ F.toSubmodule, (R.ρ t - ψ t • (1 : Module.End ℂ R)) y ∈ F.toSubmodule :=
    fun y hy => Submodule.sub_mem _ (s.apply_mem_subrepresentation t ii.succ y hy)
      (Submodule.smul_mem _ _ hy)
  let A := (R.ρ t - ψ t • (1 : Module.End ℂ R)).restrict hinv
  have hπA (y : F.toSubmodule) : π (A y) = c • π y := by
    have hc := Rep.hom_comm_apply (s.gradedProjection ii) t y
    rw [hgr] at hc
    have hAy : A y = F.toRepresentation t y - ψ t • y := by
      apply Subtype.ext
      rfl
    rw [hAy, map_sub, map_smul]
    change (s.gradedProjection ii).hom (F.toRepresentation t y) - ψ t • π y = c • π y
    rw [hc, sub_smul]
  have hπAk (k : ℕ) (y : F.toSubmodule) : π ((A ^ k) y) = c ^ k • π y := by
    induction k generalizing y with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hπA, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp ((Submodule.mem_iInf _).mp hxW t)
  have hAk : (A ^ k) ⟨x, hxsucc⟩ = 0 := by
    apply Subtype.ext
    rw [Module.End.pow_restrict, LinearMap.restrict_apply]
    exact hk
  have hπx : π ⟨x, hxsucc⟩ ≠ 0 := fun h0 =>
    hxcast ((ObjectRepFiltration.gradedProjection_eq_zero_iff s ii ⟨x, hxsucc⟩).mp h0)
  have hck : c ^ k • π ⟨x, hxsucc⟩ = 0 := by rw [← hπAk, hAk, map_zero]
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hck).resolve_right hπx)
  exact (sub_eq_zero.mp hc0).symm

end CharacterFactors

namespace PrincipalSeries.CyclicBorelAction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : BorelData G} {σ : CyclicBorelAction B}
  {V : SmoothRep.{0, u, u} ℂ G} {A : σ.Intertwiner V} {J : Module.End ℂ (B.jacquet V)}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- The Jacquet action of the generator intertwines the torus action with its twist. -/
theorem IsJacquetAction.mul_rho (hJ : σ.IsJacquetAction A J) (s : B.borel.M) :
    J * (B.jacquet V).ρ s = (B.jacquet V).ρ (σ.torusAutomorphism s) * J := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective V.representation B.borel.U
    B.trivialRadical.theta y
  have hA := LinearMap.congr_fun (A.equiv.isIntertwining' (s : G)) x
  change A.equiv (V.representation s x) = V.representation (σ.automorphism s) (A.equiv x) at hA
  change J (Jacquet.Localization.mk V.representation B.borel.U B.trivialRadical.theta
      (V.representation s x)) =
    (B.jacquet V).ρ (σ.torusAutomorphism s) (J (Jacquet.Localization.mk V.representation
      B.borel.U B.trivialRadical.theta x))
  rw [hJ, hJ, hA]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- The Jacquet action of the generator has order dividing the degree. -/
theorem IsJacquetAction.pow_degree (hJ : σ.IsJacquetAction A J) : J ^ σ.degree = 1 := by
  have hk (k : ℕ) (x : V) :
      (J ^ k) (Jacquet.Localization.mk V.representation B.borel.U B.trivialRadical.theta x) =
        Jacquet.Localization.mk V.representation B.borel.U B.trivialRadical.theta
          ((A.equiv.toLinearMap ^ k) x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hJ, ih, pow_succ, Module.End.mul_apply]
      rfl
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective V.representation B.borel.U
    B.trivialRadical.theta y
  rw [hk, A.period]
  rfl

section FixedWeights

variable {H : Type*} [Group H] [TopologicalSpace H] {B₀ : BorelData H}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
variable (J) in
/-- The trace of the Jacquet action of the generator on the generalized weight space of a
normalized character, zero when that space is not invariant. -/
def jacquetTwistCoefficient (η : B.borel.M →* ℂˣ) : ℂ :=
  restrictTrace J (jacquetWeightSpace (B := B) V η)

open Classical in
/-- On the Jacquet module of a representation with Weyl-labelled weights for the pullback of a
base character, the trace of a torus element after the Jacquet action of the generator is the
half-modulus times the sum, over the normalized characters fixed by the generator, of the
character times the trace of the Jacquet action on its generalized weight space. -/
theorem trace_rho_mul_eq_sum_fixedJacquetCharacters (N : σ.NormComparison B₀)
    (χ : B₀.UnramifiedCharacter) (labels : Finset B.W)
    (h : B.HasWeylWeights (N.pullback χ) V labels) [FiniteDimensional ℂ (B.jacquet V)]
    (hMcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s)
    (hJ : σ.IsJacquetAction A J) (t : B.borel.M) :
    LinearMap.trace ℂ (B.jacquet V) ((B.jacquet V).ρ t * J) =
      (B.borel.halfModulus t : ℂ) * ∑ η ∈ N.fixedJacquetCharacters χ labels,
        jacquetTwistCoefficient J η * (η t : ℂ) := by
  unfold jacquetTwistCoefficient
  let Φ : (B.borel.M →* ℂˣ) → (B.borel.M → ℂ) :=
    fun η s => (((B.borel.halfModulus * η) s : ℂˣ) : ℂ)
  have hΦinj : Function.Injective Φ := by
    intro η η' he
    refine MonoidHom.ext fun s => Units.ext ?_
    have hs := congrFun he s
    simp only [Φ, MonoidHom.mul_apply, Units.val_mul] at hs
    exact mul_left_cancel₀ (Units.ne_zero _) hs
  have hcomm : ∀ s s', Commute ((B.jacquet V).ρ s) ((B.jacquet V).ρ s') := fun s s' => by
    change (B.jacquet V).ρ s * (B.jacquet V).ρ s' = (B.jacquet V).ρ s' * (B.jacquet V).ρ s
    rw [← map_mul, ← map_mul, hMcomm]
  let T := labels.image (N.pullback χ).weylCharacter
  have hS : ∀ ψ, weightSpace (B.jacquet V).ρ ψ ≠ ⊥ → ψ ∈ T.image Φ := by
    intro ψ hψ
    obtain ⟨w, hw, hψw⟩ := HasCharacterFactors.exists_eq_of_weightSpace_ne_bot
      ((B.hasWeylWeights_iff _ V _).mp h) ψ hψ
    refine Finset.mem_image.mpr ⟨(N.pullback χ).weylCharacter w,
      Finset.mem_image.mpr ⟨w, by simpa using hw, rfl⟩, ?_⟩
    funext s
    exact (hψw s).symm
  have hfix (η : B.borel.M →* ℂˣ) :
      Φ η ∘ σ.torusAutomorphism = Φ η ↔ η.comp σ.torusAutomorphism.toMonoidHom = η := by
    constructor
    · intro he
      refine MonoidHom.ext fun s => Units.ext ?_
      have hs := congrFun he s
      simp only [Φ, Function.comp_apply, MonoidHom.mul_apply, Units.val_mul, hδ] at hs
      exact mul_left_cancel₀ (Units.ne_zero _) hs
    · intro he
      funext s
      have hs := DFunLike.congr_fun he s
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hs
      simp only [Φ, Function.comp_apply, MonoidHom.mul_apply, hδ, hs]
  rw [trace_mul_eq_sum_weightSpace (B.jacquet V).ρ hcomm σ.torusAutomorphism J hJ.mul_rho
    σ.degree_pos hJ.pow_degree (T.image Φ) hS t]
  rw [Finset.filter_image, Finset.sum_image (fun a _ b _ hab => hΦinj hab), Finset.mul_sum]
  unfold PrincipalSeries.CyclicBorelAction.NormComparison.fixedJacquetCharacters
  refine Finset.sum_congr (Finset.filter_congr fun η _ => hfix η) fun η _ => ?_
  simp only [Φ, MonoidHom.mul_apply, Units.val_mul]
  change (B.borel.halfModulus t : ℂ) * (η t : ℂ) *
      restrictTrace J (jacquetWeightSpace (B := B) V η) =
    (B.borel.halfModulus t : ℂ) * (restrictTrace J (jacquetWeightSpace (B := B) V η) * (η t : ℂ))
  ring

/-- The Jacquet action of the generator preserves the generalized weight space of a normalized
character fixed by the generator, and `restrictTrace` is the trace of its restriction. -/
theorem exists_mapsTo_jacquetWeightSpace_of_fixed
    (hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s)
    (hJ : σ.IsJacquetAction A J) (η : B.borel.M →* ℂˣ)
    (hη : η.comp σ.torusAutomorphism.toMonoidHom = η) :
    ∃ h : Set.MapsTo J (jacquetWeightSpace (B := B) V η) (jacquetWeightSpace (B := B) V η),
      jacquetTwistCoefficient J η = LinearMap.trace ℂ _ (J.restrict h) := by
  unfold jacquetTwistCoefficient
  have hmaps := mapsTo_weightSpace_of_twisted (B.jacquet V).ρ σ.torusAutomorphism J hJ.mul_rho
    (fun s => (((B.borel.halfModulus * η) s : ℂˣ) : ℂ))
  have hfun : (fun s => (((B.borel.halfModulus * η) s : ℂˣ) : ℂ)) ∘ σ.torusAutomorphism.symm =
      fun s => (((B.borel.halfModulus * η) s : ℂˣ) : ℂ) := by
    funext s
    have h1 := hδ (σ.torusAutomorphism.symm s)
    have h2 := DFunLike.congr_fun hη (σ.torusAutomorphism.symm s)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      at h1 h2
    simp only [Function.comp_apply, MonoidHom.mul_apply, Units.val_mul, ← h1, h2]
  rw [hfun] at hmaps
  exact ⟨hmaps, restrictTrace_eq J _ hmaps⟩

end FixedWeights

end PrincipalSeries.CyclicBorelAction

end Langlands.BaseChange.Unitary
