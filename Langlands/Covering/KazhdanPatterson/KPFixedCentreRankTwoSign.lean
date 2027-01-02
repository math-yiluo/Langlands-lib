import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoAlternative
import Langlands.Covering.KazhdanPatterson.KPFixedCentreInterpolation

/-! # Elliptic tests for a discrete target against a finite family in rank two -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange
open scoped Classical
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type} [Fintype I]
local notation "G" => GeneralLinear 2 F
private local instance : MeasurableSpace (GeneralLinear 2 F) := borel _
private local instance : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
variable (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure]
  {τ : Representation ℂ (GeneralLinear 2 F) V}

private theorem discrete_indicator (ht : τ.IsIrreducible) (hs : IsEssentiallySquareIntegrable τ)
    (X : I → SmoothRep.{0,0,0} ℂ G) (hi : ∀ i, (X i).representation.IsIrreducible)
    (hx : ∀ i, IsEssentiallySquareIntegrable (X i).representation)
    (hn : ∀ i, ¬ Nonempty (τ.Equiv (X i).representation)) :
    ∃ f : SchwartzBruhat G, IsEllipticSupported f ∧ Character.distribution μ τ hs.isAdmissible f = 1 ∧
      ∀ i, Character.distribution μ (X i).representation (hx i).isAdmissible f = 0 := by
  let E : Submodule ℂ (SchwartzBruhat G) :=
    { carrier := {g | IsEllipticSupported g}
      zero_mem' := isEllipticSupported_zero
      add_mem' := fun hx hy => IsEllipticSupported.add hx hy
      smul_mem' := fun c _ hx => IsEllipticSupported.const_mul hx c }
  let θ : Option I → SchwartzBruhat G →ₗ[ℂ] ℂ
    | none => Character.distribution μ τ hs.isAdmissible
    | some i => Character.distribution μ (X i).representation (hx i).isAdmissible
  let T := LinearMap.pi θ
  let δ := fun i : Option I => if none = i then (1 : ℂ) else 0
  suffices δ ∈ E.map T by
    obtain ⟨f,hf,he⟩ := this
    exact ⟨f,hf,congrFun he none,fun i => congrFun he (some i)⟩
  by_contra h
  obtain ⟨φ,hφ,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  let a := fun i : Option I => φ fun j => if i = j then 1 else 0
  have h0 : a none ≠ 0 := hφ
  suffices ∀ f : SchwartzBruhat G, IsEllipticSupported f → Character.distribution μ τ hs.isAdmissible f =
      ∑ i, (-(a none)⁻¹ * a (some i)) * Character.distribution μ (X i).representation (hx i).isAdmissible f by
    obtain ⟨i,he⟩ := ellipticDiscreteTraceSeparation F 2 (by decide) μ I (fun i => X i) V
      (fun i => (X i).representation) τ (fun i => (hx i).isAdmissible) hs.isAdmissible hi ht hx hs _ this
    exact hn i he
  intro f hf
  have hz : φ (T f) ∈ (E.map T).map φ := ⟨T f,⟨f,hf,rfl⟩,rfl⟩
  rw [hzero,Submodule.mem_bot] at hz
  have hsum : ∑ i, a i * θ i f = 0 := by
    rw [← hz, LinearMap.pi_apply_eq_sum_univ φ (T f)]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul,mul_comm]; rfl
  rw [Fintype.sum_option] at hsum
  change θ none f = ∑ i, (-(a none)⁻¹ * a (some i)) * θ (some i) f
  simp only [mul_assoc,← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_right hsum,neg_mul_neg,inv_mul_cancel_left₀ h0]

/-- An elliptic test with trace one on the discrete target and trace zero
or minus one on each inequivalent member of the specified family. -/
def IsRankTwoEllipticSignTest {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (τ : Representation ℂ G V) (hs : IsEssentiallySquareIntegrable τ)
    (π : ∀ i, Representation ℂ G (W i)) (ha : ∀ i, IsAdmissible (π i)) (f : SchwartzBruhat G) : Prop :=
  IsEllipticSupported f ∧ Character.distribution μ τ hs.isAdmissible f = 1 ∧
    ∀ i, ¬ Nonempty ((π i).Equiv τ) →
      Character.distribution μ (π i) (ha i) f = 0 ∨ Character.distribution μ (π i) (ha i) f = -1

/-- The other irreducibles need only be admissible. Their central characters
may differ and repeated equivalent representations are allowed. -/
theorem exists_rankTwoEllipticSignTest {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ht : τ.IsIrreducible) (hs : IsEssentiallySquareIntegrable τ)
    (π : ∀ i, Representation ℂ G (W i)) (hi : ∀ i, (π i).IsIrreducible) (ha : ∀ i, IsAdmissible (π i)) :
    ∃ f, IsRankTwoEllipticSignTest μ τ hs π ha f := by
  have hrep (i : I) : ∃ (X : SmoothRep.{0,0,0} ℂ G) (_ : X.representation.IsIrreducible)
      (hx : IsEssentiallySquareIntegrable X.representation),
      ∀ f : SchwartzBruhat G, IsEllipticSupported f → ¬ Nonempty ((π i).Equiv τ) →
      (Character.distribution μ X.representation hx.isAdmissible f = 0 ∨
        (Nonempty (τ.Equiv X.representation) ∧ Character.distribution μ X.representation hx.isAdmissible f = 1)) →
      Character.distribution μ (π i) (ha i) f = 0 ∨ Character.distribution μ (π i) (ha i) f = -1 := by
    by_cases hd : IsEssentiallySquareIntegrable (π i)
    · refine ⟨SmoothRep.of (π i) (ha i).1,hi i,hd,fun f _ hn h => Or.inl ?_⟩
      exact h.resolve_right fun he => hn ⟨he.1.some.symm⟩
    rcases rankTwo_nonpositive_of_not_discrete μ (hi i) (ha i) hd with hz|⟨X,hX,hx,he⟩
    · exact ⟨SmoothRep.of τ hs.isAdmissible.1,ht,hs,fun f hf _ _ => Or.inl (hz f hf)⟩
    refine ⟨X,hX,hx,fun f hf _ h => ?_⟩
    rw [he f hf]
    rcases h with h|⟨_,h⟩
    · exact Or.inl (by rw [h,neg_zero])
    exact Or.inr (by rw [h])
  choose X hX hx he using hrep
  let J := {i : I // ¬ Nonempty (τ.Equiv (X i).representation)}
  obtain ⟨f,hf,h1,h0⟩ := discrete_indicator μ ht hs (fun j : J => X j.val)
    (fun j => hX j.val) (fun j => hx j.val) (fun j => j.property)
  refine ⟨f,hf,h1,fun i hn => he i f hf hn ?_⟩
  by_cases h : Nonempty (τ.Equiv (X i).representation)
  · exact Or.inr ⟨h,by rw [← Character.distribution_eq_of_equiv μ hs.isAdmissible (hx i).isAdmissible h.some,h1]⟩
  exact Or.inl (h0 ⟨i,h⟩)

end Langlands.KazhdanPatterson
