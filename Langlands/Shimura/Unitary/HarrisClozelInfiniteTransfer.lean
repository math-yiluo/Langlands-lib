import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Automorphic.CanonicalRealizationCompletion
import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart

/-! # A common archimedean Hilbert constituent gives infinite transfer -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Archimedean OperatorDeterminantSlice
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

private theorem isClosedIrreducible_range {G H V : Type} [Group G] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {σ : G →* (H →L[ℂ] H)} {ρ : Representation ℂ G V}
    (hσ : IsTopologicallyIrreducible σ)
    (a : H →ₗᵢ[ℂ] V) (ha : ∀ g x, a (σ g x) = ρ g (a x)) :
    let j : (linearRepresentation σ).IntertwiningMap ρ :=
      ⟨a.toLinearMap, fun g => LinearMap.ext (ha g)⟩
    IsClosedIrreducible j.range := by
  let j : (linearRepresentation σ).IntertwiningMap ρ :=
    ⟨a.toLinearMap, fun g => LinearMap.ext (ha g)⟩
  change IsClosedIrreducible j.range
  obtain ⟨hH, hirr⟩ := hσ
  have : Nontrivial H := hH
  refine ⟨?_, a.isometry.isClosedEmbedding.isClosed_range, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hmem : a x ∈ j.range.toSubmodule := ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hx (a.injective (hmem.trans a.map_zero.symm))
  · intro W hW hc
    let B := W.toSubmodule.comap a.toLinearMap
    have hB : IsClosed (B : Set H) := hc.preimage a.continuous
    have hBinv (g : G) (x : H) (hx : x ∈ B) : σ g x ∈ B := by
      change a (σ g x) ∈ W.toSubmodule
      rw [ha]
      exact W.apply_mem_toSubmodule g hx
    rcases hirr B hB hBinv with h | h
    · left
      rw [Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := hW hz
      have hx : x ∈ B := hz
      rw [h, Submodule.mem_bot] at hx
      change a x = 0
      rw [hx, map_zero]
    · right
      apply le_antisymm hW
      rintro z ⟨x, rfl⟩
      change x ∈ B
      rw [h]
      exact Submodule.mem_top

section

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ}

local notation "Gₐ" => divisionGroup (E := E) (A := A)
local notation "G∞" => InfiniteAdelicGL E (r + 1)

variable (s : (InfiniteAdeleRing E ⊗[E] A) ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))

/-- The matrix chart on the actual infinite points of the unit group. -/
abbrev infiniteDivisionChart : InfiniteAdelicGroupPoints E Gₐ ≃* G∞ :=
  FiniteAlgebraUnits.pointChart (Module.finBasis E A) (InfiniteAdeleRing E) s

variable {H V H₀ : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [CompleteSpace H₀]

/-- Isometric embeddings of a common irreducible archimedean representation into the
two adelic restrictions give the transfer relation of the global statement. -/
theorem isInfiniteTransfer_of_commonConstituent
    (π : AdelicGL E (r + 1) →* (H →L[ℂ] H)) (τ : Representation ℂ (AdelicGroupPoints E Gₐ) V)
    (σ : G∞ →* (H₀ →L[ℂ] H₀)) (hσ : IsTopologicallyIrreducible σ)
    (a : H₀ →ₗᵢ[ℂ] H) (b : H₀ →ₗᵢ[ℂ] V)
    (ha : ∀ g x, a (σ g x) = π (AdelicGL.ofInfinite E (r + 1) g) (a x))
    (hb : ∀ g x, b (σ g x) = τ
      (AdelicGroupPoints.ofInfinite E Gₐ ((infiniteDivisionChart s).symm g)) (b x)) :
    IsInfiniteTransfer (A := A) π τ := by
  let πinf : Representation ℂ G∞ H :=
    (linearRepresentation π).comp (AdelicGL.ofInfinite E (r + 1)).toMonoidHom
  let τinf : Representation ℂ G∞ V :=
    τ.comp ((AdelicGroupPoints.ofInfinite E Gₐ).toMonoidHom.comp
      (infiniteDivisionChart s).symm.toMonoidHom)
  let j : (linearRepresentation σ).IntertwiningMap πinf :=
    ⟨a.toLinearMap, fun g => LinearMap.ext (ha g)⟩
  let aRange : H₀ ≃ₗᵢ[ℂ] j.range.toSubmodule := a.equivRange
  let f : j.range.toRepresentation.IntertwiningMap τinf :=
    { toLinearMap := b.toLinearMap.comp aRange.symm.toLinearEquiv.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := aRange.surjective y
        have hact : j.range.toRepresentation g (aRange x) = aRange (σ g x) :=
          Subtype.ext (ha g x).symm
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hact]
        change b (aRange.symm (aRange (σ g x))) = τinf g (b (aRange.symm (aRange x)))
        rw [aRange.symm_apply_apply, aRange.symm_apply_apply]
        exact hb g x }
  exact ⟨s, j.range, isClosedIrreducible_range hσ a ha, f,
    b.isometry.comp aRange.symm.isometry⟩

end

private def restrictIsometry {H V : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : H →ₗᵢ[ℂ] V) (W : Submodule ℂ V) (hj : ∀ x, j x ∈ W) : H →ₗᵢ[ℂ] W where
  toLinearMap := j.toLinearMap.codRestrict W hj
  norm_map' := j.norm_map

private theorem exists_irreducible_range_embedding {G H V₁ V₂ : Type} [Group G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {ρ : Representation ℂ G V₁} {τ : Representation ℂ G V₂}
    {S : Submodule ℂ V₁} {Q : Submodule ℂ V₂}
    {σ : G →* (H →L[ℂ] H)} (hσ : IsTopologicallyIrreducible σ)
    (a : H →ₗᵢ[ℂ] V₁) (ha₀ : ∀ x, a x ∈ S) (ha : ∀ g x, a (σ g x) = ρ g (a x))
    (d : H →ₗᵢ[ℂ] V₂) (hd₀ : ∀ x, d x ∈ Q) (hd : ∀ g x, d (σ g x) = τ g (d x)) :
    ∃ W : Submodule ℂ V₁, W ≤ S ∧ Langlands.Analysis.IsIrreducibleSubrepresentation ρ W ∧
      ∃ f : W →ₗᵢ[ℂ] V₂, (∀ x : W, f x ∈ Q) ∧
        ∀ (g : G) (x y : W), (y : V₁) = ρ g x → f y = τ g (f x) := by
  let j : (linearRepresentation σ).IntertwiningMap ρ :=
    ⟨a.toLinearMap, fun g => LinearMap.ext (ha g)⟩
  let aRange : H ≃ₗᵢ[ℂ] j.range.toSubmodule := a.equivRange
  have hW : IsClosedIrreducible j.range := isClosedIrreducible_range hσ a ha
  refine ⟨j.range.toSubmodule, ?_, ?_, d.comp aRange.symm.toLinearIsometry,
    fun x => hd₀ (aRange.symm x), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ha₀ x
  · refine ⟨hW.2.1, hW.1, (fun g _ hx => j.range.apply_mem_toSubmodule g hx), ?_⟩
    intro W hWle hWc hWinv
    let T : Subrepresentation ρ := ⟨W, fun g x hx => hWinv g x hx⟩
    exact hW.2.2 T hWle hWc
  · intro g x y he
    have hval (z : j.range.toSubmodule) : a (aRange.symm z) = (z : V₁) :=
      congrArg (fun w : j.range.toSubmodule => (w : V₁)) (aRange.apply_symm_apply z)
    have hy : aRange.symm y = σ g (aRange.symm x) := by
      apply a.injective
      rw [hval, ha, hval]
      exact he
    change d (aRange.symm y) = τ g (d (aRange.symm x))
    rw [hy]
    exact hd g (aRange.symm x)

section Canonical

local instance infiniteTransferAffine (E : Type) [Field E] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of E)

local instance infiniteTransferSmooth (E : Type) [Field E] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of E)

local instance infiniteTransferRationalGroup (E : Type) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions E n) := Submodule.addCommGroup _
local instance infiniteTransferContinuousGroup (E : Type) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions E n) := Submodule.addCommGroup _
local instance infiniteTransferFiniteSmoothGroup (E : Type) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions E n) := Submodule.addCommGroup _
local instance infiniteTransferFormsGroup (E : Type) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (AutomorphicForms E n) := Submodule.addCommGroup _
local instance infiniteTransferStableGroup (E : Type) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions E n) := Submodule.addCommGroup _
local instance infiniteTransferRealizationGroup {E : Type} [Field E] [NumberField E] {n : ℕ}
    (R : OperatorRealization E n) : AddCommGroup R.Space := Submodule.addCommGroup _

variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A] {r : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Gₐ" => divisionGroup (E := E) (A := A)
local notation "L" => Lp ℂ 2 (canonicalMeasure E GLG)
local notation "πcan" =>
  canonicalL2RightAction E GLG centralSplitTorusCharacter (isConnectedReductive_generalLinear E (Fin (r + 1)))
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)
local notation "e𝔸" => GeneralLinearGroupPoints.adelicHomeomorph E (r + 1)

omit [CompactSpace (AdeleQuotient E)] in
private theorem adelicSymm_ofInfinite (g : InfiniteAdelicGL E (r + 1)) :
    (e𝔸).symm (AdelicGL.ofInfinite E (r + 1) g) =
      AdelicGroupPoints.ofInfinite E GLG ((e∞).symm g) := by
  apply (e𝔸).injective
  rw [ContinuousMulEquiv.apply_symm_apply, GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite,
    ContinuousMulEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
/-- A common archimedean constituent of the canonical cuspidal closure and the division
summand gives infinite transfer for the band completion and the division summand. -/
theorem isInfiniteTransfer_of_canonicalConstituent
    {R : CuspidalOperatorRealization E r}
    {χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ} {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1}
    {hRχ : R.realization.HasCentralCharacter χ} {b : R.realization.UnitaryForm}
    {hb : ComputesBandInnerProduct R.realization b}
    (hcomp : HasCanonicalRealizationCompletion E r R χ hχ hRχ b hb)
    (s : (InfiniteAdeleRing E ⊗[E] A) ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    {V H : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {τ : Representation ℂ (AdelicGroupPoints E Gₐ) V} (T : Subrepresentation τ)
    (σ : InfiniteAdelicGL E (r + 1) →* (H →L[ℂ] H)) (hσ : IsTopologicallyIrreducible σ)
    (a₀ : H →ₗᵢ[ℂ] L) (ha₀ : ∀ x, a₀ x ∈ cuspidalRealizationClosure E r R)
    (ha : ∀ g x, a₀ (σ g x) = πcan (AdelicGroupPoints.ofInfinite E GLG ((e∞).symm g)) (a₀ x))
    (b₀ : H →ₗᵢ[ℂ] V) (hb₀ : ∀ x, b₀ x ∈ T.toSubmodule)
    (hact : ∀ g x, b₀ (σ g x) = τ
      (AdelicGroupPoints.ofInfinite E Gₐ ((infiniteDivisionChart s).symm g)) (b₀ x)) :
    IsInfiniteTransfer (A := A) (adelicCompletion R χ hχ hRχ b hb).action T.toRepresentation := by
  obtain ⟨_, _, _, _, J, hJ, hJact⟩ := hcomp
  have haJ (x : H) : a₀ x ∈ LinearMap.range J.toLinearMap := by
    change a₀ x ∈ Set.range J
    rw [hJ]
    exact ha₀ x
  let a : H →ₗᵢ[ℂ] b.HilbertCompletion :=
    J.equivRange.symm.toLinearIsometry.comp (restrictIsometry a₀ _ haJ)
  have hJa (x : H) : J (a x) = a₀ x := by
    exact congrArg Subtype.val (J.equivRange.apply_symm_apply (restrictIsometry a₀ _ haJ x))
  let d := restrictIsometry b₀ T.toSubmodule hb₀
  refine isInfiniteTransfer_of_commonConstituent s
    (adelicCompletion R χ hχ hRχ b hb).action T.toRepresentation σ hσ a d ?_ ?_
  · intro g x
    let u := AdelicGL.ofInfinite E (r + 1) g
    let q := AdelicGroupPoints.ofInfinite E GLG ((e∞).symm g)
    have hq : (e𝔸).symm u = q := adelicSymm_ofInfinite g
    apply J.injective
    calc
      J (a (σ g x)) = a₀ (σ g x) := hJa _
      _ = πcan q (a₀ x) := ha g x
      _ = πcan ((e𝔸).symm u) (a₀ x) :=
        congrArg (fun y : AdelicGroupPoints E GLG => πcan y (a₀ x)) hq.symm
      _ = πcan ((e𝔸).symm u) (J (a x)) :=
        congrArg (fun y : L => πcan ((e𝔸).symm u) y) (hJa x).symm
      _ = J ((adelicCompletion R χ hχ hRχ b hb).action u (a x)) := (hJact u (a x)).symm
  · intro g x
    exact Subtype.ext (hact g x)

open Langlands.Automorphic.DivisionHeckeClass in
set_option maxHeartbeats 3000000 in
/-- The spherical characters and a common archimedean occurrence give membership
in the division-side Hecke class of the cuspidal realization. -/
theorem isInHeckeClass_of_commonConstituent
    (hD : IsConnectedReductive Gₐ) (S : CuspidalOperatorRealization E r)
    (Ω : Finset (Langlands.Global.FinitePlace E))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E Gₐ)))
    (hf : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
      ∃ χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
      HasSphericalHeckeCharacterOn (divisionL2LocalAction hD p (s p hp)) Q χ ∧
      HasSphericalHeckeCharacterOn (S.realization.localRepresentation p) ⊤ χ)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (σ : InfiniteAdelicGL E (r + 1) →* (H →L[ℂ] H)) (hσ : IsTopologicallyIrreducible σ)
    (a : H →ₗᵢ[ℂ] L) (ha₀ : ∀ x, a x ∈ cuspidalRealizationClosure E r S)
    (ha : ∀ g x, a (σ g x) = canonicalL2InfiniteAction E r g (a x))
    (d : H →ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure E Gₐ)) (hd₀ : ∀ x, d x ∈ Q)
    (hd : ∀ g x, d (σ g x) = divisionL2InfiniteAction hD sInf g (d x)) :
    IsInHeckeClass hD S Ω s sInf Q := by
  unfold IsInHeckeClass
  refine ⟨hf, ?_⟩
  let ρ := canonicalL2InfiniteAction E r
  let τ := divisionL2InfiniteAction hD sInf
  have hh := exists_irreducible_range_embedding (G := InfiniteAdelicGL E (r + 1))
    (H := H) (V₁ := L) (V₂ := Lp ℂ 2 (canonicalMeasure E Gₐ))
    (ρ := ρ) (τ := τ) (S := cuspidalRealizationClosure E r S) (Q := Q) (σ := σ)
    hσ a ha₀ ha d hd₀ hd
  exact hh

end Canonical

end Langlands.Shimura.HarrisClozel
