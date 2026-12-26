import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviTempered

/-! # Tempered parameters for complex even special orthogonal Levi groups

The labelled dual product retains the residual even special orthogonal group,
including the residual plane. Its standard embedding uses the same middle
coordinates as the Hilbert block model.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
  Langlands.RealReductive MeasureTheory ArchimedeanGLFactor EvenOrthogonal.MatrixModel
open scoped _root_.Matrix

universe w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

/-- Residual torus rank in the widened flag. -/
theorem even_residual_rank : m - c.last + 1 = m + 1 - c.widen.last := by
  have := SplitBC.last_le c
  rw [EvenOrthogonal.Cuts.last_widen]
  omega

/-- The residual torus character in the coordinate system of the widened flag. -/
def middleCharacter (δ : TorusCharacter (m - c.last + 1)) :
    TorusCharacter (m + 1 - c.widen.last) := fun i => δ (Fin.cast (even_residual_rank c).symm i)

private theorem diagonal_reindex {a d : ℕ} (h : a = d) (δ : TorusCharacter a)
    (z : ComplexWeil) :
    Units.mapEquiv (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congrArg (size .sp) h))).toRingEquiv.toMulEquiv
      (diagonal .sp (torusValue δ z)) =
      diagonal .sp (torusValue (fun i => δ (Fin.cast h.symm i)) z) := by
  subst d
  rfl

theorem resEquiv_evenParameter (δ : TorusCharacter (m - c.last + 1)) (z : ComplexWeil) :
    resEquiv c ℂ (evenParameter (m - c.last) δ z) =
      diagonal .sp (torusValue (middleCharacter c δ) z) :=
  diagonal_reindex (even_residual_rank c) δ z

/-- The dual Levi in block coordinates for a widened even flag. -/
abbrev EvenDualLevi := c.widen.Blocks ℂ × evenSO (m - c.last) true ℂ

/-- The embedding in the connected dual group. -/
def widenedEvenLeviEmbedding : EvenDualLevi c →* evenSO m true ℂ :=
  (evenLeviM m ℂ true c).subtype.comp (evenLeviBlockEquiv c true).toMonoidHom

theorem coe_widenedEvenLeviEmbedding (p : EvenDualLevi c) :
    (widenedEvenLeviEmbedding c p : GeneralLinear (size .sp (m + 1)) ℂ) =
      leviHom .sp c.widen ℂ (p.1, resEquiv c ℂ p.2) := rfl

/-- Assemble the GL parameters and the residual SO parameter in the dual Levi. -/
def evenLeviWeil (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    (ψ : ComplexWeil →* evenSO (m - c.last) true ℂ) : ComplexWeil →* EvenDualLevi c :=
  (MonoidHom.pi fun k => glParameter (χ k)).prod ψ

theorem evenLeviWeil_block (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    (ψ : ComplexWeil →* evenSO (m - c.last) true ℂ) (z : ComplexWeil) (k : c.widen.ends) :
    (evenLeviWeil c χ ψ z).1 k = glParameter (χ k) z := rfl

theorem evenLeviWeil_residual (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    (ψ : ComplexWeil →* evenSO (m - c.last) true ℂ) (z : ComplexWeil) :
    (evenLeviWeil c χ ψ z).2 = ψ z := rfl

theorem evenLeviWeil_diagonal (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    (δ : TorusCharacter (m - c.last + 1)) :
    (widenedEvenLeviEmbedding c).comp (evenLeviWeil c χ (evenParameter (m - c.last) δ)) =
      evenParameter m (assembleCharacter c.widen χ (middleCharacter c δ)) := by
  have h := leviParameter_bcParameter c.widen .sp
    (assembleCharacter c.widen χ (middleCharacter c δ))
  simp only [blockCharacter_assembleCharacter, residualCharacter_assembleCharacter] at h
  ext z : 1
  apply Subtype.ext
  have he := congrArg (fun f : ComplexWeil →* points .sp (m + 1) ℂ =>
    (f z : GeneralLinear (size .sp (m + 1)) ℂ)) h
  rw [coe_leviParameter, coe_bcParameter, coe_bcParameter] at he
  rw [MonoidHom.comp_apply, coe_widenedEvenLeviEmbedding, evenLeviWeil_residual,
    resEquiv_evenParameter, coe_evenParameter]
  exact he

/-- Residual special orthogonal conjugacy induces special orthogonal conjugacy
in the ambient group. -/
theorem evenLeviWeil_conjugate (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    {δ : TorusCharacter (m - c.last + 1)}
    {ψ : ComplexWeil →* evenSO (m - c.last) true ℂ}
    (hψ : ConjugateIn (evenSO (m - c.last) true ℂ) (evenParameter (m - c.last) δ) ψ) :
    ConjugateIn (evenSO m true ℂ)
      (evenParameter m (assembleCharacter c.widen χ (middleCharacter c δ)))
      ((widenedEvenLeviEmbedding c).comp (evenLeviWeil c χ ψ)) := by
  rw [← evenLeviWeil_diagonal]
  obtain ⟨g, hg, h⟩ := hψ
  let u : EvenDualLevi c := (1, ⟨g, hg⟩)
  refine ⟨_, (widenedEvenLeviEmbedding c u).property, fun z => ?_⟩
  change ((widenedEvenLeviEmbedding c (evenLeviWeil c χ ψ z)) : GeneralLinear (size .sp (m + 1)) ℂ) = _
  suffices he : evenLeviWeil c χ ψ z =
      u * evenLeviWeil c χ (evenParameter (m - c.last) δ) z * u⁻¹ by
    rw [he, map_mul, map_mul, map_inv]
    rfl
  refine Prod.ext ?_ (Subtype.ext (h z))
  change _ = (1 : c.widen.Blocks ℂ) * _ * (1 : c.widen.Blocks ℂ)⁻¹
  rw [one_mul, inv_one, mul_one]
  rfl

/-- The Hilbert representation is realized by tempered factors with the given
labelled parameters. -/
def IsEvenLeviParameter (π : HilbertRepresentation.{0, w}
    (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
      (evenPerm_widen m true c)).pair.leviSubgroup)
    (φ : ComplexWeil →* EvenDualLevi c) : Prop :=
  ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
    (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ))
    (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    (ψ : ComplexWeil →* evenSO (m - c.last) true ℂ),
    IsHilbertBlockModel _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
      (fun h => absurd h (by decide))) π τ σ ∧
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.widen.width k)) (τ k) ∧
      IsGLCharacterParameter (τ k) (χ k)) ∧
    IsIrreducibleUnitaryTempered (specialComplex (m - c.last)) σ ∧
    IsEvenParameter (m - c.last) σ ψ ∧ φ = evenLeviWeil c χ ψ

/-- Uniform entry bounds for the chosen GL representatives and the residual parameter. -/
def BoundedEvenLevi (φ : ComplexWeil →* EvenDualLevi c) : Prop :=
  (∀ z (k : c.widen.ends) (i j : Fin (c.widen.width k)), ‖((φ z).1 k).val i j‖ ≤ 1) ∧
    IsBoundedParameter ((MonoidHom.snd _ _).comp φ)

section Properties

variable {c} {π : HilbertRepresentation.{0, w}
    (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
      (evenPerm_widen m true c)).pair.leviSubgroup} {φ : ComplexWeil →* EvenDualLevi c}

theorem IsEvenLeviParameter.continuous (h : IsEvenLeviParameter c π φ) : Continuous φ := by
  obtain ⟨_, _, χ, _, _, _, _, hψ, rfl⟩ := h
  exact (continuous_pi fun k => continuous_glParameter (χ k)).prodMk hψ.continuous

theorem IsEvenLeviParameter.bounded (h : IsEvenLeviParameter c π φ) : BoundedEvenLevi c φ := by
  obtain ⟨_, _, _, _, _, hτ, _, hψ, rfl⟩ := h
  exact ⟨fun z k i j => norm_glParameter_le (hτ k).2.unitary z i j, hψ.isBoundedParameter⟩

theorem IsEvenLeviParameter.ambient (h : IsEvenLeviParameter c π φ) :
    Continuous ((widenedEvenLeviEmbedding c).comp φ) ∧
      IsBoundedParameter ((widenedEvenLeviEmbedding c).comp φ) := by
  obtain ⟨_, _, χ, _, _, hτ, _, ⟨d, hd, _, hψ⟩, rfl⟩ := h
  have hc := evenLeviWeil_conjugate c χ hψ
  have hu := isUnitary_assembleCharacter c.widen (fun k => (hτ k).2.unitary)
    (δ := middleCharacter c (dataCharacter d)) (fun i z => hd _ z)
  exact ⟨hc.continuous (continuous_evenParameter _ _),
    hc.isBoundedParameter ((isBoundedParameter_evenParameter_iff _ _).mpr hu)⟩

end Properties

/-- Assembly from a tempered Levi representation using separate GL and residual inputs. -/
theorem exists_isEvenLeviParameter (hGL : TemperedGLParameterStatement.{w})
    (hT : EvenTemperedPresentationStatement.{w} (m - c.last))
    (π : HilbertRepresentation.{0, w}
      (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m true c)).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    (μ : Measure (specialComplexLevi m c).zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsTempered (specialComplexLevi m c) π μ) :
    ∃ φ, IsEvenLeviParameter c π φ ∧ Continuous φ ∧ BoundedEvenLevi c φ := by
  obtain ⟨τ, σ, hB, hτ, hσ⟩ := specialComplex_exists_temperedBlocks c hGL π hπu hπi μ hπ
  choose χ hχ using fun k => exists_glCharacterParameter (hτ k).2
  let : MeasurableSpace (specialComplex (m - c.last)).zeroGroup := borel _
  have : BorelSpace (specialComplex (m - c.last)).zeroGroup := ⟨rfl⟩
  have := (specialComplex (m - c.last)).locallyCompactSpace_zeroGroup
  obtain ⟨ψ, hψ, _, _⟩ := exists_isEvenParameter hT Measure.haar hσ.2.1 hσ.1
    (hσ.2.2 Measure.haar inferInstance)
  have h : IsEvenLeviParameter c π (evenLeviWeil c χ ψ) :=
    ⟨τ, σ, χ, ψ, hB, fun k => ⟨(hτ k).1, hχ k⟩, hσ, hψ, rfl⟩
  exact ⟨_, h, h.continuous, h.bounded⟩

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
