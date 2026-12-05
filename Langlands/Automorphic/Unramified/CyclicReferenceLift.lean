import Langlands.Global.HeckeNormPower
import Langlands.Group.GL.UnramifiedCharacter
import Langlands.Global.RankinSelberg.ArchimedeanDeterminantProducts
import Langlands.BaseChange.CuspidalSigmaLiftConductorFromGlobalization
import Langlands.TraceFormula.GeneralLinearSupercuspidalGlobalizationProof
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof
import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction
import Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist

/-! # Cuspidal reference classes and their cyclic lifts -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uV

open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic
open scoped NNReal

variable {F : Type} [Field F] [NumberField F]

/-- An unramified unitary character of the completion at a finite place `v` is the local
component at `v` of a unitary power `‖·‖^{it}` of the idelic norm. -/
theorem exists_normPower_finiteComponent_eq (v : FinitePlace F)
    (μ : (FiniteCompletion F v)ˣ →* ℂˣ)
    (hμ : (padicField v).canonicalTopologicalData.IsUnramifiedCharacter μ)
    (h1 : ∀ a, ‖(μ a : ℂ)‖ = 1) :
    ∃ t : ℝ, ((HeckeCharacter.normPower F ((t : ℂ) * Complex.I)).finiteComponent v).toMonoidHom =
      μ := by
  let T := (padicField v).canonicalTopologicalData
  let ϖ : (FiniteCompletion F v)ˣ := T.uniformizerUnit
  have hnorm (a : (FiniteCompletion F v)ˣ) :
      ‖(a : FiniteCompletion F v)‖ = T.normalizedAbs (a : FiniteCompletion F v) :=
    (RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm F v _).symm
  set L : ℝ := Real.log ‖(ϖ : FiniteCompletion F v)‖ with hL
  have hL0 : L ≠ 0 := by
    have hpos : 0 < T.normalizedAbs (ϖ : FiniteCompletion F v) := T.normalizedAbs_pos ϖ.ne_zero
    have hne : T.normalizedAbs (ϖ : FiniteCompletion F v) ≠ 1 := by
      intro h
      have h0 := (T.ord_eq_zero_iff_normalizedAbs ϖ).mpr h
      change T.ord T.uniformizer = 0 at h0
      rw [T.ord_uniformizer] at h0
      exact one_ne_zero h0
    rw [hL, hnorm]
    intro h
    rcases Real.log_eq_zero.mp h with h' | h' | h'
    · exact hpos.ne' h'
    · exact hne h'
    · linarith
  set z : ℂˣ := μ ϖ with hz
  refine ⟨Complex.arg (z : ℂ) / L, ?_⟩
  set χ := ((HeckeCharacter.normPower F ((Complex.arg (z : ℂ) / L : ℝ) * Complex.I)).finiteComponent
    v).toMonoidHom
  have hχ : T.IsUnramifiedCharacter χ := by
    intro a ha
    have ha' : T.normalizedAbs (a : FiniteCompletion F v) = 1 := by
      have he : T.normalizedAbsUnits a = 1 := MonoidHom.mem_ker.mp ha
      change (((T.normalizedAbsUnits a).val : ℝ≥0) : ℝ) = 1
      rw [he]
      rfl
    apply Units.ext
    change ((HeckeCharacter.normPower F _).finiteComponent v a : ℂ) = 1
    rw [HeckeCharacter.normPower_finiteComponent, hnorm, ha', Real.log_one]
    simp
  have hval : χ ϖ = z := by
    apply Units.ext
    change ((HeckeCharacter.normPower F _).finiteComponent v ϖ : ℂ) = z
    rw [HeckeCharacter.normPower_finiteComponent, ← hL]
    have hz1 : ‖(z : ℂ)‖ = 1 := h1 ϖ
    have hmul : ((Complex.arg (z : ℂ) / L : ℝ) : ℂ) * Complex.I * (L : ℂ) =
        (Complex.arg (z : ℂ) : ℂ) * Complex.I := by
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0
      push_cast
      field_simp
    rw [hmul]
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hz1, Complex.ofReal_one, one_mul] at this
    exact this
  rw [T.eq_unramifiedCharacter χ hχ, T.eq_unramifiedCharacter μ hμ]
  exact congrArg T.unramifiedCharacter hval


section Normalize

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicGroupPoints Langlands.Global.CuspidalPairFunctionalEquation
open Langlands.GeneralLinear Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.TraceFormula Langlands.BaseChange Langlands.Correspondence

local instance referenceGlobalGLAffine (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
local instance referenceGlobalGLSmooth (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
local instance referenceRationalGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance referenceContinuousGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance referenceSmoothGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance referenceFormsGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance referenceLocalGroup {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (D : LocalRealization K n p) : AddCommGroup D.Space :=
  Submodule.addCommGroup _

variable {K : Type} [Field K] [NumberField K]

/-- Every finite family of irreducible supercuspidal representations at finitely many places,
together with an auxiliary place outside them, occurs up to unramified twists in one
cuspidal presentation with irreducible admissible components. -/
theorem exists_cuspidalPresentation_prescribedSupercuspidals
    [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (Sc : Finset (FinitePlace K)) (hSc : Sc.Nonempty)
    (vaux : FinitePlace K) (haux : vaux ∉ Sc)
    (V : FinitePlace K → Type uV) [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (ρ : ∀ p : FinitePlace K,
      Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) (V p))
    (hρ : ∀ p ∈ Sc, (ρ p).IsIrreducible ∧ IsSupercuspidal (ρ p)) :
    ∃ (R : CuspidalOperatorRealization K r) (D : CuspidalSpectralPresentation.{0, 0} R),
      HasIrreducibleAdmissibleComponents D ∧
      ∀ p ∈ Sc, (D.localComponent p).IsSupercuspidal ∧
        ∃ ξ : Quasicharacter (p.adicCompletion K),
          (padicField p).canonicalTopologicalData.IsUnramifiedCharacter ξ.toMonoidHom ∧
          Nonempty ((twist (ξ.toMonoidHom.comp determinant) (ρ p)).Equiv
            (D.localComponent p).representation) := by
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
  let T := Gm (Spec (CommRingCat.of K))
  let i : T.toGrp ⟶ G := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
  have hG := GroupScheme.isConnectedReductive_generalLinear K (Fin (r + 1))
  let : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) K
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
    normOneHaarRightInvariant K G hG.smooth hG.connectedSpace
  let (p : FinitePlace K) : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) :=
    borel _
  let (p : FinitePlace K) : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
  let (p : FinitePlace K) :
      LocallyCompactSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := by
    let : ValuativeRel (p.adicCompletion K) := (topologicalData p).valuativeRel
    let : IsNonarchimedeanLocalField (p.adicCompletion K) := (topologicalData p).localField
    exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
  let (p : FinitePlace K) :
      TotallyDisconnectedSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := by
    let : ValuativeRel (p.adicCompletion K) := (topologicalData p).valuativeRel
    let : IsNonarchimedeanLocalField (p.adicCompletion K) := (topologicalData p).localField
    exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
  exact prescribedSupercuspidalsInCuspidalPresentation K r
    generalLinearSupercuspidalGlobalization.{0, uV} generalLinearCuspidalSummandRealization.{0}
    parabolicDynamic T i hi PUnit (splitTorus.gmIso (Spec (CommRingCat.of K)))
    hs.isCentralSplitTorus.2 Sc hSc vaux haux V ρ hρ

variable [CompactSpace (AdeleQuotient K)] {r : ℕ} {T : CuspidalOperatorRealization K r}

/-- If a twist `χ ⊗ ρ` is equivalent to `σ`, and `g` acts on `ρ` by `c` and on `σ` by `d`,
then `χ g * c = d`. -/
theorem twist_scalar_mul_eq {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (χ : G →* ℂˣ) (e : (twist χ ρ).Equiv σ) (g : G) {c d : ℂ} (hV : Nontrivial V)
    (hρ : ∀ y, ρ g y = c • y) (hσ : ∀ y, σ g y = d • y) : (χ g : ℂ) * c = d := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  have h2 : twist χ ρ g x = ((χ g : ℂ) * c) • x := by
    change (χ g : ℂ) • ρ g x = _
    rw [hρ, smul_smul]
  rw [h2, map_smul, hσ] at h1
  have hex : e.toIntertwiningMap x ≠ 0 := by
    intro h0
    apply hx
    exact e.toLinearEquiv.injective ((e.toLinearEquiv_apply x).trans
      (h0.trans (map_zero e.toLinearEquiv).symm))
  exact smul_left_injective ℂ hex h1

/-- If a character twist `μ ∘ det` of a representation `R` with unitary central character is
equivalent to the component at `p` of a presentation of a realization with unitary central
character, then `μ` is unitary. -/
theorem norm_eq_one_of_twist_equiv_localComponent
    (D : CuspidalSpectralPresentation.{0, 0} T)
    (hT : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T)
    (p : FinitePlace K) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) V)
    (hR : R.IsIrreducible) (ω : (p.adicCompletion K)ˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter R GeneralLinear.scalar ω)
    (hω1 : ∀ a, ‖(ω a : ℂ)‖ = 1) (μ : (p.adicCompletion K)ˣ →* ℂˣ)
    (e : (twist (μ.comp determinant) R).Equiv (D.localComponent p).representation)
    (a : (p.adicCompletion K)ˣ) : ‖(μ a : ℂ)‖ = 1 := by
  obtain ⟨χ, hχ1, hχ⟩ := hT
  have hloc := D.localComponent_hasCentralCharacter p χ hχ
  have := (Representation.irreducible_iff_isSimpleModule_asModule R).mp hR
  have hnt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (r + 1)
    (p.adicCompletion K))) R.asModule
  have hc := twist_scalar_mul_eq (μ.comp determinant) e
    (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) a) hnt (hω a)
    (LocalRealization.representation_scalar_of_hasCentralCharacter _ χ hloc a)
  have hdet : determinant (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) a) = a ^ (r + 1) := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) a) = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have hn := congrArg norm hc
  rw [MonoidHom.comp_apply, hdet, map_pow, Units.val_pow_eq_pow_val, norm_mul, norm_pow,
    hω1, mul_one] at hn
  have hχa : ‖((HeckeCharacter.finiteComponent χ p a : ℂˣ) : ℂ)‖ = 1 := hχ1 _
  rw [hχa] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero r)).mp hn

/-- An irreducible supercuspidal representation `R` of `GL_{r+1}(K_p)` with unitary central
character is equivalent to the component at `p` of a cuspidal presentation, with irreducible
admissible components, of a cuspidal realization with unitary central character, whose
components at `p`, `v₁` and `v₂` are supercuspidal. -/
theorem exists_unitaryPresentation_localComponent_equiv
    (p v₁ v₂ vaux : FinitePlace K) (hp : vaux ≠ p) (h₁ : vaux ≠ v₁) (h₂ : vaux ≠ v₂)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) V)
    (hRi : R.IsIrreducible) (hRs : IsSupercuspidal R) (ω : (p.adicCompletion K)ˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter R GeneralLinear.scalar ω)
    (hω1 : ∀ a, ‖(ω a : ℂ)‖ = 1) :
    ∃ (T₀ : CuspidalOperatorRealization K r) (D₀ : CuspidalSpectralPresentation.{0, 0} T₀),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T₀ ∧
      HasIrreducibleAdmissibleComponents D₀ ∧
      (D₀.localComponent p).IsSupercuspidal ∧ (D₀.localComponent v₁).IsSupercuspidal ∧
      (D₀.localComponent v₂).IsSupercuspidal ∧
      Nonempty (R.Equiv (D₀.localComponent p).representation) := by
  have hfamily (q : FinitePlace K) :
      ∃ (W : Type uV) (_ : AddCommGroup W) (_ : Module ℂ W)
        (S : Representation ℂ (GeneralLinear (r + 1) (q.adicCompletion K)) W),
        (S.IsIrreducible ∧ IsSupercuspidal S) ∧
        ∀ hq : q = p, Nonempty ((show Representation ℂ (GeneralLinear (r + 1)
          (q.adicCompletion K)) V from hq.symm ▸ R).Equiv S) := by
    by_cases hq : q = p
    · subst q
      exact ⟨V, inferInstance, inferInstance, R, ⟨hRi, hRs⟩,
        fun _ => ⟨Representation.Equiv.refl _⟩⟩
    · let : ValuativeRel (q.adicCompletion K) := (topologicalData q).valuativeRel
      let : IsNonarchimedeanLocalField (q.adicCompletion K) := (topologicalData q).localField
      obtain ⟨W, wAdd, wModule, S, -, hiS, hsS, -⟩ :=
        BaseChange.supercuspidalExistence.{0, uV} (q.adicCompletion K) (r + 1) (Nat.succ_pos r)
      exact ⟨W, wAdd, wModule, S, ⟨hiS, hsS⟩, fun h => False.elim (hq h)⟩
  choose W Wadd Wmodule ρ hρ h₀ using hfamily
  classical
  have haux : vaux ∉ ({p, v₁, v₂} : Finset (FinitePlace K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hp, h₁, h₂⟩
  obtain ⟨T₀, D₀, hD₀, hSc⟩ := exists_cuspidalPresentation_prescribedSupercuspidals r
    {p, v₁, v₂} ⟨p, by simp⟩ vaux haux W ρ (fun q _ => hρ q)
  obtain ⟨hDp, ξ, hξ, eξ⟩ := hSc p (by simp)
  have hD₁ := (hSc v₁ (by simp)).1
  have hD₂ := (hSc v₂ (by simp)).1
  have eR : Nonempty ((twist (ξ.toMonoidHom.comp determinant) R).Equiv
      (D₀.localComponent p).representation) := by
    obtain ⟨e₀⟩ := h₀ p rfl
    obtain ⟨e⟩ := eξ
    exact ⟨(twistEquiv _ e₀).trans e⟩
  obtain ⟨s, hu, -⟩ := NormPowerTwist.exists_normPower_twist T₀
  let ν := HeckeCharacter.normPower K (-s)
  obtain ⟨μ', hμ', ⟨e'⟩⟩ := Langlands.BaseChange.exists_unramifiedTwist_equiv_heckeDeterminantTwist D₀ ν p R ξ hξ eR
    (HeckeCharacter.normPower_isUnramifiedAt K (-s) p)
  have hμ'1 := norm_eq_one_of_twist_equiv_localComponent (D₀.heckeDeterminantTwist ν) hu p R hRi
    ω hω hω1 μ'.toMonoidHom e'
  obtain ⟨t, ht⟩ := exists_normPower_finiteComponent_eq p μ'.toMonoidHom⁻¹
    (fun x hx => by
      change (μ'.toMonoidHom x)⁻¹ = 1
      rw [show μ'.toMonoidHom x = 1 from hμ' hx, inv_one])
    (fun a => by
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hμ'1 a, inv_one])
  let ν₂ := HeckeCharacter.normPower K ((t : ℂ) * Complex.I)
  refine ⟨_, (D₀.heckeDeterminantTwist ν).heckeDeterminantTwist ν₂,
    TraceFormula.hasUnitaryCentralCharacter_heckeDeterminantTwist (r := r) hu ν₂
      (NormPowerTwist.norm_normPower_ofReal_mul_I t),
    (D₀.heckeDeterminantTwist ν).heckeDeterminantTwist_hasIrreducibleAdmissibleComponents ν₂
      (D₀.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents ν hD₀),
    heckeDeterminantTwistSupercuspidal K _ (D₀.heckeDeterminantTwist ν) ν₂ p
      (heckeDeterminantTwistSupercuspidal K T₀ D₀ ν p hDp),
    heckeDeterminantTwistSupercuspidal K _ (D₀.heckeDeterminantTwist ν) ν₂ v₁
      (heckeDeterminantTwistSupercuspidal K T₀ D₀ ν v₁ hD₁),
    heckeDeterminantTwistSupercuspidal K _ (D₀.heckeDeterminantTwist ν) ν₂ v₂
      (heckeDeterminantTwistSupercuspidal K T₀ D₀ ν v₂ hD₂), ?_⟩
  let δ := determinantQuasiCharacter (padicField p) r.succPNat
    (quasicharacterBase p (ν₂.finiteComponent p))
  have hone : δ * μ'.toMonoidHom.comp determinant = 1 := by
    refine MonoidHom.ext fun g => ?_
    have hg := DFunLike.congr_fun ht (determinant g)
    change (ν₂.finiteComponent p).toMonoidHom (determinant g) *
      μ'.toMonoidHom (determinant g) = 1
    rw [hg, MonoidHom.inv_apply, inv_mul_cancel]
  have e₂ := (twistEquiv δ e').trans
    (heckeTwistAtCompletionEquiv (D₀.heckeDeterminantTwist ν) p ν₂)
  rw [twist_twist, hone, twist_one] at e₂
  exact ⟨e₂⟩

end Normalize

end Langlands.Automorphic.Unramified
