import Langlands.BaseChange.KappaJacquetLocalCharacter
import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Group.GL.BlockDeterminant
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Representation.Jacquet.NormalizedJacquetCharacter

/-! # The determinant-twisted Jacquet character relation with normalization -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory
open scoped NNReal

universe uG uH uV uW u

section LocalValues

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ}
  {A : Module.End ℂ V} {g : G} {c : ℂ}

/-- A further smooth scalar twist of the representation multiplies a local twisted
character value by that scalar character at the point. -/
theorem HasTwistedCharacterValue.twist (h : HasTwistedCharacterValue ρ hρ A g c)
    (ψ : G →* ℂˣ) (hψ : IsOpen (ψ.ker : Set G)) (h' : IsAdmissible (Langlands.twist ψ ρ)) :
    HasTwistedCharacterValue (Langlands.twist ψ ρ) h' A g ((ψ g : ℂ) * c) := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro μ _
  obtain ⟨U, hU, hgU, hval⟩ := h μ
  let W : Set G := (fun x => g⁻¹ * x) ⁻¹' (ψ.ker : Set G)
  have hgW : g ∈ W := by
    change ψ (g⁻¹ * g) = 1
    simp
  refine ⟨U ∩ W, hU.inter (hψ.preimage (continuous_const.mul continuous_id)),
    ⟨hgU, hgW⟩, fun f hf => ?_⟩
  have hw : characterMultiplyTest ψ hψ f = (ψ g : ℂ) • f := by
    apply Subtype.ext
    funext x
    change (ψ x : ℂ) * f x = (ψ g : ℂ) * f x
    by_cases hx : f x = 0
    · rw [hx, mul_zero, mul_zero]
    · have hψx : ψ (g⁻¹ * x) = 1 := (hf hx).2
      rw [map_mul, map_inv, inv_mul_eq_one] at hψx
      rw [hψx]
  rw [twistedDistribution_twist_eq_comp μ ρ hρ A ψ hψ h', LinearMap.comp_apply, hw, map_smul,
    hval f (hf.trans Set.inter_subset_left), smul_eq_mul, mul_assoc]

/-- An equivariant change of carrier transports the local character with its twisting map. -/
theorem HasTwistedCharacterValue.of_equiv (h : HasTwistedCharacterValue ρ hρ A g c)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G W} (hτ : IsAdmissible τ) (e : ρ.Equiv τ) :
    HasTwistedCharacterValue τ hτ (e.toLinearEquiv.conj A) g c := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro μ _
  simpa only [twistedDistribution_eq_of_equivalent μ hρ hτ e A] using h μ

/-- The local twisted character of a pullback along a topological group isomorphism
gives the local value of the original twisted character at the image point. -/
theorem HasTwistedCharacterValue.of_comp_equiv
    {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (e : H ≃ₜ* G) (hpull : IsAdmissible (ρ.comp e.toMonoidHom)) {x : H}
    (h : HasTwistedCharacterValue (ρ.comp e.toMonoidHom) hpull A x c) :
    HasTwistedCharacterValue ρ hρ A (e x) c := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  intro μ _
  let ν : Measure H := μ.map e.symm
  let _ : ν.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hmap : ν.map e = μ := by
    change Measure.map (e : H → G) (Measure.map (e.symm : G → H) μ) = μ
    have hme : Measurable (e : H → G) := e.continuous.measurable
    have hmes : Measurable (e.symm : G → H) := e.symm.continuous.measurable
    rw [Measure.map_map hme hmes,
      show (e : H → G) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  have he : MeasurePreserving e ν μ := ⟨e.continuous.measurable, hmap⟩
  obtain ⟨U, hU, hxU, hval⟩ := h ν
  refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, by simpa using hxU, fun f hf => ?_⟩
  let f' := Hecke.TestFunction.pullback e.toHomeomorph f
  have hf' : Function.support f' ⊆ U := by
    intro y hy
    have hy' : e.symm (e y) ∈ U := hf (show f (e y) ≠ 0 from hy)
    simpa using hy'
  have hback : Hecke.TestFunction.pullback e.symm.toHomeomorph f' = f := by
    ext y
    change f (e (e.symm y)) = f y
    rw [e.apply_symm_apply]
  have ht := twistedDistribution_comp_equiv e ν ρ hρ hpull A f'
  rw [hback] at ht
  have hchange (μ' : Measure G) [μ'.IsHaarMeasure] (hμ' : μ' = μ) :
      twistedDistribution μ' ρ hρ A f = twistedDistribution μ ρ hρ A f := by
    subst μ'
    rfl
  exact ((hchange (ν.map e) hmap).symm.trans (ht.symm.trans (hval f' hf'))).trans
    (congrArg (c * ·) (he.integral_comp e.toHomeomorph.measurableEmbedding f))

end LocalValues

section Levi

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear n F) V} {κ : Fˣ →* Circle} {A : Module.End ℂ V}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem unipotent_le_kappaDeterminantKernel :
    B.unipotentSubgroup F ≤ (kappaDeterminantCharacter κ n).ker := by
  rintro g ⟨p, hp, rfl⟩
  have hproj : B.leviProjection F p = 1 := hp
  change (Circle.toUnits.comp κ) (determinant p.val) = 1
  rw [determinant_blockParabolic B p, hproj]
  simp

/-- The descended determinant-twist operator on the model used by `normalizedJacquetOf`. -/
def kappaNormalizedJacquetEnd (hA : IsKappaIntertwiner κ ρ A) :
    Module.End ℂ (B.JacquetModule ρ) :=
  (B.jacquetModuleEquiv ρ).symm.conj
    (kappaJacquetEnd ρ (kappaDeterminantCharacter κ n) A hA.2 (B.unipotentSubgroup F)
      (unipotent_le_kappaDeterminantKernel B))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem kappaNormalizedJacquetEnd_mk (hA : IsKappaIntertwiner κ ρ A) (v : V) :
    kappaNormalizedJacquetEnd B hA (B.jacquetMk ρ v) = B.jacquetMk ρ (A v) := by
  apply (B.jacquetModuleEquiv ρ).injective
  rw [kappaNormalizedJacquetEnd, LinearEquiv.conj_apply_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm,
    B.jacquetModuleEquiv_mk, B.jacquetModuleEquiv_mk]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Normalizing the Levi action by a scalar modulus preserves its determinant covariance. -/
theorem kappaNormalizedJacquetEnd_covariance (hA : IsKappaIntertwiner κ ρ A)
    (δ : B.Levi F →* ℝ≥0ˣ) (m : B.Levi F) :
    B.normalizedJacquetOf δ ρ m ∘ₗ kappaNormalizedJacquetEnd B hA =
      (κ (determinant (B.leviEmbedding F m)) : ℂ) •
        (kappaNormalizedJacquetEnd B hA ∘ₗ B.normalizedJacquetOf δ ρ m) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, kappaNormalizedJacquetEnd_mk,
    B.normalizedJacquetOf_mk, map_smul]
  have he : ρ (B.leviEmbedding F m) (A v) =
      (κ (determinant (B.leviEmbedding F m)) : ℂ) • A (ρ (B.leviEmbedding F m) v) :=
    LinearMap.congr_fun (hA.2 (B.leviEmbedding F m)) v
  rw [he, map_smul, smul_comm]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable [LocallyCompactSpace (B.Levi F)]

/-- Comparison at a determinant-kernel Levi element with a basis of Iwahori contractions.
The normalized Jacquet local value is multiplied by the positive square root of the modulus. -/
def KappaNormalizedJacquetLocalCharacterStatement
    (ρ : Representation ℂ (GeneralLinear n F) V) (κ : Fˣ →* Circle) : Prop :=
  ∀ (_hκ : Continuous κ) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (hA : IsKappaIntertwiner κ ρ A) (δ : B.Levi F →* ℝ≥0ˣ)
    (_hδ : IsOpen (δ.ker : Set (B.Levi F)))
    (hJ : IsAdmissible (B.normalizedJacquetOf δ ρ)) (m : B.Levi F),
    (B.leviEmbedding F m) ∈ (kappaDeterminantCharacter κ n).ker →
    (∀ U : Set (GeneralLinear n F), IsOpen U → (1 : GeneralLinear n F) ∈ U →
      ∃ K : OpenSubgroup (GeneralLinear n F), IsCompact (K : Set (GeneralLinear n F)) ∧
        (K : Set (GeneralLinear n F)) ⊆ U ∧
        Jacquet.IsIwahoriContraction K (B.unipotentSubgroup F) (B.leviSubgroup F)
          (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F m)) →
    ∀ {c d : ℂ}, HasTwistedCharacterValue ρ hρ A (B.leviEmbedding F m) c →
      HasTwistedCharacterValue (B.normalizedJacquetOf δ ρ) hJ
        (kappaNormalizedJacquetEnd B hA) m d →
      c = ((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) * d

theorem kappaNormalizedJacquetLocalCharacter : KappaNormalizedJacquetLocalCharacterStatement B ρ κ := by
  intro hκ hρ A hA δ hδ hJ m hm hbasis c d hc hd
  let _ := LocalFieldTopology.generalLinear_nonarchimedean F n
  let M := B.leviSubgroup F
  let N := B.unipotentSubgroup F
  let hMN := B.leviSubgroup_le_normalizer_unipotentSubgroup F
  let hM := B.isClosed_leviSubgroup F
  let _ : LocallyCompactSpace M := hM.locallyCompactSpace
  let e := B.leviEquivContinuous F
  let E := B.normalizedJacquetOfUntwistEquiv δ ρ
  let σ := Jacquet.action ρ N M hMN
  have hσ : IsAdmissible σ := B.isAdmissible_action_of_normalizedJacquetOf δ hδ ρ hJ
  have htw : IsAdmissible (Langlands.twist (Jacquet.inverseHalfCharacter δ)⁻¹
      (B.normalizedJacquetOf δ ρ)) :=
    (isAdmissible_twist_iff _ _ (B.isOpen_ker_inverseHalfCharacter_inv δ hδ)).mpr hJ
  have hpull : IsAdmissible (σ.comp e.toMonoidHom) :=
    (isAdmissible_iff_of_equiv E).mp htw
  have h1 := hd.twist _ (B.isOpen_ker_inverseHalfCharacter_inv δ hδ) htw
  rw [B.inverseHalfCharacter_inv_apply] at h1
  have h2 := h1.of_equiv hpull E
  let D := kappaJacquetEnd ρ (kappaDeterminantCharacter κ n) A hA.2 N
    (unipotent_le_kappaDeterminantKernel B)
  have hD : E.toLinearEquiv.conj (kappaNormalizedJacquetEnd B hA) = D := by
    apply LinearMap.ext
    intro v
    change (B.jacquetModuleEquiv ρ).conj ((B.jacquetModuleEquiv ρ).symm.conj D) v = D v
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
  rw [hD] at h2
  have h3 := HasTwistedCharacterValue.of_comp_equiv (hρ := hσ) e hpull h2
  exact kappaJacquetLocalCharacter hρ (kappaDeterminantKernel κ hκ n).isOpen
    A hA.2 (unipotent_le_kappaDeterminantKernel B) hM hMN hσ (e m) hm hbasis hc h3

end Levi

end Langlands.BaseChange
