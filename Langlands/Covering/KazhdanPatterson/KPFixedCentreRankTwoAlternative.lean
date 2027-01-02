import Langlands.Covering.KazhdanPatterson.KPRankTwoTargetDichotomy
import Langlands.Covering.KazhdanPatterson.KPOppositeEllipticValues
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # The sign of a nondiscrete elliptic character in rank two -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
local notation "G" => GeneralLinear 2 F
private local instance : MeasurableSpace (GeneralLinear 2 F) := borel _
private local instance : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
variable (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure]
  {π : Representation ℂ (GeneralLinear 2 F) W} {τ : Representation ℂ (GeneralLinear 2 F) V}

/-- On elliptic tests the trace vanishes or is the negative of a single
irreducible essentially square-integrable character. -/
def HasRankTwoNonpositiveEllipticTrace (π : Representation ℂ G W) (hπ : IsAdmissible π) : Prop :=
  (∀ f : SchwartzBruhat G, IsEllipticSupported f → Character.distribution μ π hπ f = 0) ∨
  ∃ (X : SmoothRep.{0,0,0} ℂ G) (_ : X.representation.IsIrreducible)
    (hs : IsEssentiallySquareIntegrable X.representation),
    ∀ f : SchwartzBruhat G, IsEllipticSupported f →
      Character.distribution μ π hπ f = -Character.distribution μ X.representation hs.isAdmissible f

omit [CharZero F] in
private theorem principal_zero (χ : Fin 2 → Fˣ →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
    (f : SchwartzBruhat G) (hf : IsEllipticSupported f) :
    Character.distribution μ (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ ho) f = 0 := by
  refine eq_of_hasLocalValue_of_support μ _ 0 f fun x hx => ?_
  refine ⟨0,rankTwoLinearPrincipal_elliptic_zero χ ho (hf x hx) μ,Set.univ,isOpen_univ,Set.mem_univ _,?_⟩
  intro g _
  rw [zero_mul]
  rfl

/-- The principal series dichotomy and the adjacent pair sequence give
the two possibilities outside the essentially square-integrable spectrum. -/
theorem rankTwo_nonpositive_of_not_discrete (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (hn : ¬ IsEssentiallySquareIntegrable π) : HasRankTwoNonpositiveEllipticTrace μ π ha := by
  have hsc : ¬ GeneralLinear.IsSupercuspidal π := fun h => hn
    (padicSupercuspidalEssentialSquareIntegrability (CharZeroLocalField.residueChar F)
      (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F) 2 (by decide) W π hi h)
  rcases rankTwo_target_dichotomy hi ha hsc with ⟨χ,ho,_,⟨e⟩⟩ | ⟨χ,ho,hχ,j,hj⟩
  · left
    rw [Character.distribution_eq_of_equiv μ ha (rankTwoLinearPrincipal_admissible χ ho) e]
    exact principal_zero μ χ ho
  have hord : ∃ ρ : Fin 2 → Fˣ →* ℂˣ, (∀ i, IsOpen ((ρ i).ker : Set Fˣ)) ∧
      ρ 0 = ρ 1 * kpAbsoluteValueCharacter F ∧ (ρ = χ ∨ ρ ∘ Fin.rev = χ) := by
    rw [IsRankTwoNonexceptional,not_and_or,not_ne_iff,not_ne_iff] at hχ
    rcases hχ with h|h
    · refine ⟨χ,ho,?_,Or.inl rfl⟩
      ext x : 1
      exact div_eq_iff_eq_mul'.mp (show χ 0 x / χ 1 x = kpAbsoluteValueCharacter F x from DFunLike.congr_fun h x)
    refine ⟨χ ∘ Fin.rev,fun i => ho _,?_,Or.inr ?_⟩
    · change χ 1 = χ 0 * kpAbsoluteValueCharacter F
      ext x : 1
      have he : χ 0 x / χ 1 x = (kpAbsoluteValueCharacter F x)⁻¹ := DFunLike.congr_fun h x
      rw [MonoidHom.mul_apply,← div_eq_iff_eq_mul',← inv_div,he,inv_inv]
    · funext i
      fin_cases i <;> rfl
  obtain ⟨ρ,hop,hdesc,hord'⟩ := hord
  obtain ⟨X,Z,⟨hX,hZ,i,p,hinj,hsurj,hex⟩,hess⟩ := exists_rankTwoSpecialPair ρ hop hdesc
  rcases hord' with he|he
  · rw [he] at hX
    obtain ⟨e⟩ := hX.nonempty_equiv_of_subrepresentation hi j hj
    exact (hn ((isEssentiallySquareIntegrable_iff_of_equiv e).mpr hess)).elim
  rw [he] at hZ
  obtain ⟨e⟩ := hZ.nonempty_equiv_of_subrepresentation hi j hj
  have haZ := (isAdmissible_iff_of_equiv e).mp ha
  have haY := rankTwoLinearPrincipal_admissible ρ hop
  let Y := SmoothRep.of (rankTwoLinearPrincipal ρ) haY.1
  have hseq : SmoothRep.IsShortExact (A := X) (B := Y) (C := Z) i p :=
    ⟨hinj,hsurj,Submodule.ext fun v => (hex v).symm⟩
  have hadd := Character.distribution_eq_add_of_isShortExact μ X Y Z hess.isAdmissible haY haZ i p hseq
  refine Or.inr ⟨X,hX.1,hess,?_⟩
  intro f hf
  have hz : Character.distribution μ Y.representation haY f = 0 := principal_zero μ ρ hop f hf
  rw [hadd,LinearMap.add_apply] at hz
  rw [Character.distribution_eq_of_equiv μ ha haZ e]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)

private theorem discrete_test (hi : τ.IsIrreducible) (hs : IsEssentiallySquareIntegrable τ) :
    ∃ f : SchwartzBruhat G, IsEllipticSupported f ∧ Character.distribution μ τ hs.isAdmissible f ≠ 0 := by
  by_contra! hn
  obtain ⟨i,_⟩ := ellipticDiscreteTraceSeparation F 2 (by decide) μ Empty (fun _ => V) V
    (fun _ => τ) τ (fun _ => hs.isAdmissible) hs.isAdmissible (fun _ => hi) hi
    (fun _ => hs) hs (fun _ => 1) (fun f hf => by simpa using hn f hf)
  exact i.elim

/-- A positive scalar comparison on elliptic tests identifies the ordinary
rank-two representation, even without assuming it tempered. -/
theorem rankTwo_equiv_of_positive_elliptic_trace (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (ht : τ.IsIrreducible) (hs : IsEssentiallySquareIntegrable τ) {s : ℝ} (hp : 0 < s)
    (h : ∀ f : SchwartzBruhat G, IsEllipticSupported f →
      Character.distribution μ π ha f = (s : ℂ) * Character.distribution μ τ hs.isAdmissible f) :
    Nonempty (π.Equiv τ) ∧ s = 1 := by
  obtain ⟨f,hf,hn⟩ := discrete_test μ ht hs
  by_cases hd : IsEssentiallySquareIntegrable π
  · obtain ⟨_,⟨e⟩⟩ := ellipticDiscreteTraceSeparation F 2 (by decide) μ Unit (fun _ => V) W
      (fun _ => τ) π (fun _ => hs.isAdmissible) ha (fun _ => ht) hi (fun _ => hs) hd
      (fun _ => s) (fun g hg => by simpa only [Fintype.sum_unique] using h g hg)
    have hh := h f hf
    rw [Character.distribution_eq_of_equiv μ ha hs.isAdmissible e] at hh
    have h1 := mul_right_cancel₀ hn (hh.symm.trans (one_mul _).symm)
    exact ⟨⟨e⟩,by exact_mod_cast h1⟩
  rcases rankTwo_nonpositive_of_not_discrete μ hi ha hd with hz|⟨X,hX,hxs,hneg⟩
  · exact (mul_ne_zero (by exact_mod_cast hp.ne') hn ((h f hf).symm.trans (hz f hf))).elim
  obtain ⟨_,⟨e⟩⟩ := ellipticDiscreteTraceSeparation F 2 (by decide) μ Unit (fun _ => V) X
    (fun _ => τ) X.representation (fun _ => hs.isAdmissible) hxs.isAdmissible (fun _ => ht) hX
    (fun _ => hs) hxs (fun _ => -(s : ℂ)) (fun g hg => by
      rw [Fintype.sum_unique,neg_mul,← h g hg,hneg g hg,neg_neg])
  have hh := (h f hf).symm.trans (hneg f hf)
  rw [Character.distribution_eq_of_equiv μ hxs.isAdmissible hs.isAdmissible e,← neg_one_mul] at hh
  have he := mul_right_cancel₀ hn hh
  have he' : s = -1 := by exact_mod_cast he
  linarith

end Langlands.KazhdanPatterson
