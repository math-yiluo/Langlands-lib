import Langlands.Shimura.PEL.HarrisInfinitesimalEquivalence
import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs
import Langlands.Shimura.LocallyFiniteIntertwinerCount
import Langlands.Representation.TensorProduct.Schur
import Langlands.Shimura.RelativeCohomologyHeckeDecomposition

/-! # Automorphic multiplicities from a discrete decomposition

Let `𝒜_χ₀` be the automorphic forms of the Harris similitude group on which the positive real
scalars act by `χ₀`, and suppose `𝒜_χ₀` is the internal direct sum of the ranges of injective
maps `Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀` intertwining the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`, with
irreducible `(𝔤_ℂ, K_∞)`-modules `(P_t)_K` and irreducible `U_t`. For a real representation `Q`
whose finite part is irreducible and whose central character restricts to `χ₀` on the positive
real scalars, and an irreducible admissible representation `π` of `GG(𝔸_f)`, the multiplicity
`m(Q, π)` is the number of `t` with `Q ≅_inf P_t` and `σ_t ≅ π`:

* `realTensorOperators`, `characterFormOperators`: the three actions as one family of operators;
* `automorphicMultiplicityEquiv`: the multiplicity maps `Q_K ⊗ U → 𝒜` are the intertwiners
  into `𝒜_χ₀`;
* `finrank_characterFormIntertwiners_eq_card`, `automorphicMultiplicity_eq_card`: the count.

See `HarrisAutomorphicMultiplicityCount.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal Langlands.Archimedean Langlands.Shimura.LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The index of the operators of `K_∞`, of `𝔤_ℂ` and of `GG(𝔸_f)`. -/
abbrev AutomorphicOperatorIndex :=
  (D.archimedeanCentralizer C ⊕ D.complexLieAlgebra) ⊕ D.rationalInvolution.FiniteAdelicPoints

variable (χ₀ : positiveRealScalars →* ℂˣ)

/-- The operators of `K_∞`, of `𝔤_ℂ` and of `GG(𝔸_f)` on the forms `𝒜_χ₀`. -/
def characterFormOperators : AutomorphicOperatorIndex D C →
    Module.End ℂ (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀) :=
  Sum.elim
    (Sum.elim
      (fun k => D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ₀
        (D.positiveRealScalarStabilizer_commute C) k)
      fun X => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ₀
        (D.positiveRealScalarStabilizer_ad C) X)
    fun g => D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ₀ g

variable {D C}

/-- The operators of `K_∞` and of `𝔤_ℂ` on the first factor, and of `GG(𝔸_f)` on the second
factor, of `P_K ⊗ U`. -/
def realTensorOperators (P : RealRepresentation.{0,0,0,0} D C) {U : Type*} [AddCommGroup U]
    [Module ℂ U] (σ : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) :
    AutomorphicOperatorIndex D C → Module.End ℂ (P.finitePart.toSubmodule ⊗[ℂ] U) :=
  Sum.elim (fun i => (P.gkOperators i).rTensor U) fun g => (σ g).lTensor _

/-- The intertwiners `P_K ⊗ U → 𝒜_χ₀` of the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`. -/
abbrev characterFormIntertwiners (P : RealRepresentation.{0,0,0,0} D C) {U : Type*}
    [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) :=
  operatorIntertwiners (k := ℂ)
    (Y := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (realTensorOperators P σ) (characterFormOperators D C χ₀)

/-- The three intertwining conditions of a map `P_K ⊗ U → 𝒜_χ₀` as one family. -/
theorem realTensorOperators_intertwining (P : RealRepresentation.{0,0,0,0} D C) {U : Type*}
    [AddCommGroup U] [Module ℂ U] (σ : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U)
    (Ψ : P.finitePart.toSubmodule ⊗[ℂ] U →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (hK : ∀ k : D.archimedeanCentralizer C,
      Ψ ∘ₗ (P.compactAction k).rTensor U =
        D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ₀
          (D.positiveRealScalarStabilizer_commute C) k ∘ₗ Ψ)
    (hL : ∀ X : D.complexLieAlgebra,
      Ψ ∘ₗ (P.lie X).rTensor U =
        D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ₀
          (D.positiveRealScalarStabilizer_ad C) X ∘ₗ Ψ)
    (hG : ∀ g : D.rationalInvolution.FiniteAdelicPoints,
      Ψ ∘ₗ (σ g).lTensor P.finitePart.toSubmodule =
        D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ₀ g ∘ₗ Ψ)
    (i : AutomorphicOperatorIndex D C) :
    Ψ ∘ₗ realTensorOperators P σ i = characterFormOperators D C χ₀ i ∘ₗ Ψ := by
  rcases i with (k | X) | g
  · exact hK k
  · exact hL X
  · exact hG g

/-- If the central character `ω` of `Q` is `χ₀` on the positive real scalars, the values of
every automorphic multiplicity map of `Q` lie in `𝒜_χ₀`. -/
theorem automorphicMultiplicitySpace_apply_mem (Q : RealRepresentation.{0,0,0,0} D C)
    {ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution Q.linearAction ω)
    (hχ₀ : ∀ a : positiveRealScalars, ω (scalarCentral D.rationalInvolution a.1) = χ₀ a)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U}
    (f : automorphicMultiplicitySpace D C Q π) (v : Q.finitePart.toSubmodule ⊗[ℂ] U) :
    f.1 v ∈ D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀ := by
  have hK : ∀ k : D.archimedeanCentralizer C,
      f.1 ∘ₗ (Q.compactAction k).rTensor U = D.automorphicKAction C k ∘ₗ f.1 := f.2.1
  refine (mem_characterVectors _ _ _).mpr fun a => ?_
  have hka : ((D.positiveRealScalarStabilizer C a : D.archimedeanCentralizer C) :
      D.rationalInvolution.Points ℝ) = (scalarCentral D.rationalInvolution a.1 :
        D.rationalInvolution.Points ℝ) := rfl
  have hc : Q.compactAction (D.positiveRealScalarStabilizer C a) =
      (ω (scalarCentral D.rationalInvolution a.1) : ℂ) • LinearMap.id :=
    LinearMap.ext fun x => KottwitzReal.RealRepresentation.compactAction_center hω _ _ hka x
  have h : D.automorphicKAction C (D.positiveRealScalarStabilizer C a) (f.1 v) =
      f.1 ((Q.compactAction (D.positiveRealScalarStabilizer C a)).rTensor U v) :=
    (LinearMap.congr_fun (hK (D.positiveRealScalarStabilizer C a)) v).symm
  have h2 : (Q.compactAction (D.positiveRealScalarStabilizer C a)).rTensor U v =
      (ω (scalarCentral D.rationalInvolution a.1) : ℂ) • v := by
    rw [hc, LinearMap.rTensor_smul, LinearMap.rTensor_id]
    rfl
  exact h.trans ((congrArg f.1 h2).trans ((f.1.map_smul _ v).trans
    (congrArg (fun c : ℂˣ => (c : ℂ) • f.1 v) (hχ₀ a))))

/-- **Multiplicity maps as intertwiners into `𝒜_χ₀`.** If the central character of `Q` is `χ₀`
on the positive real scalars, the automorphic multiplicity maps `Q_K ⊗ U → 𝒜` are the
intertwiners `Q_K ⊗ U → 𝒜_χ₀` of the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`. -/
def automorphicMultiplicityEquiv (Q : RealRepresentation.{0,0,0,0} D C)
    {ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution Q.linearAction ω)
    (hχ₀ : ∀ a : positiveRealScalars, ω (scalarCentral D.rationalInvolution a.1) = χ₀ a)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) :
    automorphicMultiplicitySpace D C Q π ≃ₗ[ℂ] characterFormIntertwiners χ₀ Q π where
  toFun f := ⟨LinearMap.codRestrict _ f.1 (automorphicMultiplicitySpace_apply_mem χ₀ Q hω hχ₀ f),
    by
      obtain ⟨hK, hL, hG⟩ := f.2
      refine LevelHecke.mem_operatorIntertwiners_iff_comp.mpr ?_
      rintro ((k | X) | g) <;> refine LinearMap.ext fun v => Subtype.ext ?_
      · exact LinearMap.congr_fun (hK k) v
      · exact LinearMap.congr_fun (hL X) v
      · exact LinearMap.congr_fun (hG g) v⟩
  invFun f := ⟨(D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀).subtype ∘ₗ
      f.1, by
    have hf := LevelHecke.mem_operatorIntertwiners_iff_comp.mp f.2
    exact ⟨fun k => LinearMap.ext fun v =>
        congrArg Subtype.val (LinearMap.congr_fun (hf (Sum.inl (Sum.inl k))) v),
      fun X => LinearMap.ext fun v =>
        congrArg Subtype.val (LinearMap.congr_fun (hf (Sum.inl (Sum.inr X))) v),
      fun g => LinearMap.ext fun v =>
        congrArg Subtype.val (LinearMap.congr_fun (hf (Sum.inr g)) v)⟩⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  left_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- **Counting intertwiners into `𝒜_χ₀`.** Let `𝒜_χ₀` be the internal direct sum of the ranges
of injective maps `Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀` intertwining the three actions, with
irreducible `(𝔤_ℂ, K_∞)`-modules `(P_t)_K` and irreducible `σ_t`. For `Q` with irreducible
finite part and an irreducible admissible `π`, the intertwiners `Q_K ⊗ U → 𝒜_χ₀` form a space
of dimension the number of `t` with `Q ≅_inf P_t` and `σ_t ≅ π`. -/
theorem finrank_characterFormIntertwiners_eq_card {T : Type*} [DecidableEq T]
    (P : T → RealRepresentation.{0,0,0,0} D C) {U : T → Type*} [∀ t, AddCommGroup (U t)]
    [∀ t, Module ℂ (U t)]
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (hinj : ∀ t, Function.Injective (Ψ t))
    (hint : DirectSum.IsInternal fun t => LinearMap.range (Ψ t))
    (hΨ : ∀ t i, Ψ t ∘ₗ realTensorOperators (P t) (σU t) i =
      characterFormOperators D C χ₀ i ∘ₗ Ψ t)
    (hP : ∀ t, IsIrreducibleGKModule (P t).compactAction (P t).lie)
    (hσ : ∀ t, (σU t).IsIrreducible)
    (Q : RealRepresentation.{0,0,0,0} D C) (hQ : IsIrreducibleGKModule Q.compactAction Q.lie)
    {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U') (hπa : IsAdmissible π)
    (hπi : π.IsIrreducible) (S : Finset T)
    (hS : ∀ t, t ∈ S ↔ Q.IsInfinitesimallyEquivalent (P t) ∧ Nonempty (π.Equiv (σU t))) :
    Module.finrank ℂ (characterFormIntertwiners χ₀ Q π) = S.card := by
  choose φ₀ hφ₀ hφ₀ne hφ₀span using fun t => Q.exists_gkIntertwiner_line (P t) hQ (hP t)
  choose ψ₀ hψ₀ hψ₀ne hψ₀span using fun t => exists_intertwiner_line π (σU t) hπa hπi (hσ t)
  let d := HarishChandraPair.internalDecomposition
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (N := fun t => (P t).finitePart.toSubmodule) (U := U) Ψ hinj hint
  have hd : ∀ t i, d.inclusion t ∘ₗ realTensorOperators (P t) (σU t) i =
      characterFormOperators D C χ₀ i ∘ₗ d.inclusion t := by
    intro t i
    rw [HarishChandraPair.internalDecomposition_inclusion]
    exact hΨ t i
  have h1 : ∀ t, TensorProduct.map (φ₀ t) (ψ₀ t) ∈
      operatorIntertwiners (realTensorOperators Q π) (realTensorOperators (P t) (σU t)) := by
    intro t
    rw [LevelHecke.mem_operatorIntertwiners_iff_comp]
    rintro (i | g) <;> refine TensorProduct.ext' fun x u => ?_
    · change TensorProduct.map (φ₀ t) (ψ₀ t) ((Q.gkOperators i).rTensor U' (x ⊗ₜ u)) =
        ((P t).gkOperators i).rTensor (U t) (TensorProduct.map (φ₀ t) (ψ₀ t) (x ⊗ₜ u))
      rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ[ℂ] ψ₀ t u) (LinearMap.congr_fun (hφ₀ t i) x)
    · change TensorProduct.map (φ₀ t) (ψ₀ t) ((π g).lTensor _ (x ⊗ₜ u)) =
        (σU t g).lTensor _ (TensorProduct.map (φ₀ t) (ψ₀ t) (x ⊗ₜ u))
      rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.lTensor_tmul]
      exact congrArg (φ₀ t x ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (hψ₀ t g) u)
  have h2 : ∀ t, ∀ f ∈ operatorIntertwiners (realTensorOperators Q π)
      (realTensorOperators (P t) (σU t)), ∃ c : ℂ, f = c • TensorProduct.map (φ₀ t) (ψ₀ t) := by
    intro t f hf
    rw [LevelHecke.mem_operatorIntertwiners_iff_comp] at hf
    exact TensorProductSchur.exists_eq_smul_map Q.gkOperators (P t).gkOperators (fun g => π g)
      (fun g => σU t g) (φ₀ t) (ψ₀ t) (hφ₀span t) (hψ₀span t) f (fun i => hf (Sum.inl i))
      (fun g => hf (Sum.inr g))
  have h3 : ∀ t, t ∈ S ↔ TensorProduct.map (φ₀ t) (ψ₀ t) ≠ 0 := by
    intro t
    rw [hS, TensorProductSchur.map_ne_zero_iff, hφ₀ne, hψ₀ne]
  have key := LocallyFiniteDecomposition.finrank_operatorIntertwiners_eq_card (k := ℂ)
    (X := Q.finitePart.toSubmodule ⊗[ℂ] U')
    (M := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (N := fun t => (P t).finitePart.toSubmodule ⊗[ℂ] U t) d
    (realTensorOperators Q π) (characterFormOperators D C χ₀)
    (fun t => realTensorOperators (P t) (σU t)) hd
    (fun t => TensorProduct.map (φ₀ t) (ψ₀ t)) h1 h2 S h3
  exact key

/-- **The automorphic multiplicity as a count.** Under the hypotheses of
`finrank_characterFormIntertwiners_eq_card`, if moreover the central character of `Q` is `χ₀`
on the positive real scalars, then `m(Q, π)` is the number of `t` with `Q ≅_inf P_t` and
`σ_t ≅ π`. -/
theorem automorphicMultiplicity_eq_card {T : Type*} [DecidableEq T]
    (P : T → RealRepresentation.{0,0,0,0} D C) {U : T → Type*} [∀ t, AddCommGroup (U t)]
    [∀ t, Module ℂ (U t)]
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (hinj : ∀ t, Function.Injective (Ψ t))
    (hint : DirectSum.IsInternal fun t => LinearMap.range (Ψ t))
    (hΨ : ∀ t i, Ψ t ∘ₗ realTensorOperators (P t) (σU t) i =
      characterFormOperators D C χ₀ i ∘ₗ Ψ t)
    (hP : ∀ t, IsIrreducibleGKModule (P t).compactAction (P t).lie)
    (hσ : ∀ t, (σU t).IsIrreducible)
    (Q : RealRepresentation.{0,0,0,0} D C) (hQ : IsIrreducibleGKModule Q.compactAction Q.lie)
    {ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution Q.linearAction ω)
    (hχ₀ : ∀ a : positiveRealScalars, ω (scalarCentral D.rationalInvolution a.1) = χ₀ a)
    {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U') (hπa : IsAdmissible π)
    (hπi : π.IsIrreducible) (S : Finset T)
    (hS : ∀ t, t ∈ S ↔ Q.IsInfinitesimallyEquivalent (P t) ∧ Nonempty (π.Equiv (σU t))) :
    automorphicMultiplicity D C Q π = S.card :=
  (automorphicMultiplicityEquiv χ₀ Q hω hχ₀ π).finrank_eq.trans
    (finrank_characterFormIntertwiners_eq_card χ₀ P σU Ψ hinj hint hΨ hP hσ Q hQ π hπa hπi S hS)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
