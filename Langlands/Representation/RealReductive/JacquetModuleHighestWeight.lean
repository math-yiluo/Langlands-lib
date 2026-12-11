import Langlands.Algebra.HarishChandra.RootKernelEigenvector
import Langlands.Algebra.HarishChandra.VermaCharacter
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement
import Langlands.Representation.RealReductive.JacquetModuleChainCondition

/-! # Highest weight vectors in subquotients of the Jacquet module

Let `𝔥` be a split Cartan subalgebra of `𝔤_ℂ` containing the regular element `H₀` of a
parabolic pair, and `Y ∈ 𝔥` real-regular such that `𝔥` and the root vectors of the roots with
positive real part at `Y` normalize `𝔫_ℂ`. For a finitely generated `(𝔤_ℂ, K)`-module `X`
with `X / 𝔫 X` finite dimensional on which `Z(𝔤_ℂ)` acts locally finitely, every strict
inclusion `V' < V''` of `𝔤_ℂ`-stable subspaces of the Jacquet module `X^*[𝔫]` has a vector
`q ∈ V'' \ V'` that is an eigenvector of `π(H₀)` modulo `V'`, with eigenvalue in a finite set
that does not depend on `V'` and `V''`, provided the central characters of the mirror Verma
right ideals have finite fibres. With the chain criterion of `JacquetModuleChainCondition`,
the `𝔤_ℂ`-stable subspaces of `X^*[𝔫]` satisfy both chain conditions. This is the argument of
Wallach 1988, Lemma 4.1.3 (printed pp. 109–110), for the right action on `X^*[𝔫]`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra LieModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- A subspace of the dual stable under the transposes of the Lie operators is stable under the
transposes of the operators of `U(𝔤_ℂ)`. -/
theorem comp_lift_mem_of_isLieStableDual (X : GKModule.{u, v, w} R)
    {W : Submodule ℂ (Module.Dual ℂ X.Space)} (hW : X.IsLieStableDual W)
    (a : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
    ∀ l ∈ W, l ∘ₗ UniversalEnvelopingAlgebra.lift ℂ X.lieAction a ∈ W := by
  have hs : Function.Surjective
      (UniversalEnvelopingAlgebra.mkAlgHom ℂ R.complexLieAlgebra) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs a
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro l hl
    rw [AlgHom.commutes, AlgHom.commutes]
    convert W.smul_mem r hl using 1
    ext x
    simp [Module.algebraMap_end_apply]
  | ι x =>
    intro l hl
    have hx : UniversalEnvelopingAlgebra.mkAlgHom ℂ R.complexLieAlgebra (TensorAlgebra.ι ℂ x) =
        UniversalEnvelopingAlgebra.ι ℂ x := rfl
    rw [hx, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hW x l hl
  | mul a b ha hb =>
    intro l hl
    rw [map_mul, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    exact hb _ (ha l hl)
  | add a b ha hb =>
    intro l hl
    rw [map_add, map_add, LinearMap.comp_add]
    exact add_mem (ha l hl) (hb l hl)

/-- **Finitely many central characters.** If `X` is finitely generated over `U(𝔤_ℂ)` and every
vector is `Z(𝔤_ℂ)`-finite, the algebra characters of `Z(𝔤_ℂ)` vanishing on the annihilator of
`X` are finitely many: `z ↦ (z x_i)_i`, for generators `x_i`, maps `Z(𝔤_ℂ)` to a
finite-dimensional space with kernel the annihilator. -/
theorem finite_centerCharacters (X : GKModule.{u, v, w} R) (hfg : X.IsFinitelyGenerated)
    (hZ : ∀ x : X.Space, IsEnvelopingCenterFinite R X.lieAction x) :
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ | ∀ z : R.envelopingCenter,
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction
        (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) = 0 → χ z = 0}.Finite := by
  classical
  let _ : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  have hfin : Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space := hfg
  obtain ⟨s, hs⟩ := hfin.fg_top
  set π := UniversalEnvelopingAlgebra.lift ℂ X.lieAction with hπ
  let Sp : X.Space → Submodule ℂ X.Space := fun x =>
    Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
      π (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) x)
  have : ∀ x : s, FiniteDimensional ℂ (Sp x) := fun x => hZ x
  let Φ : R.envelopingCenter →ₗ[ℂ] ((x : s) → Sp x) := LinearMap.pi fun x =>
    LinearMap.codRestrict (Sp x)
      ((LinearMap.applyₗ (x : X.Space)) ∘ₗ π.toLinearMap ∘ₗ
        R.envelopingCenter.val.toLinearMap)
      fun z => Submodule.subset_span ⟨z, rfl⟩
  refine (finite_algHom_of_ker Φ).subset fun χ hχ z hz => hχ z ?_
  have hzs : ∀ x ∈ s, π (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) x = 0 :=
    fun x hx => congrArg Subtype.val (congrFun hz ⟨x, hx⟩)
  refine LinearMap.ext fun y => ?_
  have hy : y ∈ Submodule.span (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
      (s : Set X.Space) := by
    rw [hs]
    exact Submodule.mem_top
  rw [LinearMap.zero_apply]
  induction hy using Submodule.span_induction with
  | mem x hx => exact hzs x hx
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul a x _ hx =>
    change π (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (π a x) = 0
    rw [← Module.End.mul_apply, ← map_mul, ← Subalgebra.mem_center_iff.mp z.2 a, map_mul,
      Module.End.mul_apply, hx, map_zero]

/-- **The eigenvalue hypothesis of the chain criterion from highest weights.** Let `𝔥` be a
split Cartan subalgebra of `𝔤_ℂ` containing `H₀` (`H₀ ∈ 𝔥` with `(H₀ : 𝔤_ℂ)` the regular
element `P.regularComplex`), `Y ∈ 𝔥` real-regular, and suppose that `𝔥` and the positive root
submodule of `Y` normalize `𝔫_ℂ`, and that for every character `χ` of `Z(𝔤_ℂ)` only finitely
many `λ ∈ 𝔥^*` have `z - χ(z) ∈ R_Y(λ)` for all central `z`. For `X` finitely generated with
`X / 𝔫 X` finite dimensional and `Z(𝔤_ℂ)`-finite vectors, there is a finite set `S` of
eigenvalues: every strict inclusion `V' < V''` of `𝔤_ℂ`-stable subspaces of `X^*[𝔫]` has
`q ∈ V'' \ V'` and `c ∈ S` with `q ∘ π(H₀) - c q ∈ V'`. -/
theorem exists_eigenvalue_finset_of_splitCartan [FiniteDimensional ℂ R.complexLieAlgebra]
    (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (hfg : X.IsFinitelyGenerated)
    (hZ : ∀ x : X.Space, IsEnvelopingCenterFinite R X.lieAction x)
    {H : LieSubalgebra ℂ R.complexLieAlgebra} (hC : IsSplitCartan H)
    (H₀ : H) (hH₀ : (H₀ : R.complexLieAlgebra) = P.regularComplex)
    {Y : H} (hY : IsRealRegular H Y)
    (hHn : ∀ h : H, ∀ y ∈ P.complexNilradical,
      ⁅(h : R.complexLieAlgebra), y⁆ ∈ P.complexNilradical)
    (hYn : ∀ E ∈ positiveRootSubmodule H Y, ∀ y ∈ P.complexNilradical,
      ⁅E, y⁆ ∈ P.complexNilradical)
    (hfin : ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, {lam : H →ₗ[ℂ] ℂ | ∀ z : R.envelopingCenter,
      (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) -
        algebraMap ℂ _ (χ z) ∈ vermaIdeal H Y lam}.Finite) :
    ∃ S : Finset ℂ, ∀ V' V'' : X.JacquetSubmodules P, V'.1 < V''.1 →
      ∃ q ∈ V''.1, q ∉ V'.1 ∧ ∃ c ∈ S,
        q ∘ₗ X.lieAction P.regularComplex - c • q ∈ V'.1 := by
  classical
  set π := UniversalEnvelopingAlgebra.lift ℂ X.lieAction with hπ
  set Cset := {χ : R.envelopingCenter →ₐ[ℂ] ℂ | ∀ z : R.envelopingCenter,
    π (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) = 0 → χ z = 0} with hCset
  have hCfin : Cset.Finite := finite_centerCharacters X hfg hZ
  set Lset := ⋃ χ ∈ Cset, {lam : H →ₗ[ℂ] ℂ | ∀ z : R.envelopingCenter,
    (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) -
      algebraMap ℂ _ (χ z) ∈ vermaIdeal H Y lam} with hLset
  have hLfin : Lset.Finite := hCfin.biUnion fun χ _ => hfin χ
  refine ⟨(hLfin.image fun lam => lam H₀).toFinset, ?_⟩
  intro V' V'' hlt
  obtain ⟨l, hlV'', hlV'⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨k, hk⟩ := (mem_jacquetModule_iff P X l).mp (V''.2.1 hlV'')
  set N := X.nilradicalPower P k with hN
  set A := V''.1 ⊓ N.dualAnnihilator with hA
  have := finiteDimensional_dualAnnihilator_nilradicalPower P X k
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_right
  -- the transposed operators
  let σ : R.complexLieAlgebra →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ X.Space) :=
    Module.Dual.transpose ∘ₗ X.lieAction.toLinearMap
  have hσapp : ∀ (E : R.complexLieAlgebra) (m : Module.Dual ℂ X.Space),
      σ E m = m ∘ₗ X.lieAction E := fun _ _ => rfl
  let ρ : H →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ X.Space) := σ ∘ₗ H.toSubmodule.subtype
  have hρapp : ∀ (h : H) (m : Module.Dual ℂ X.Space),
      ρ h m = m ∘ₗ X.lieAction (h : R.complexLieAlgebra) := fun _ _ => rfl
  have hab : ∀ a b : H, ⁅(a : R.complexLieAlgebra), (b : R.complexLieAlgebra)⁆ = 0 :=
    fun a b => by
      have := hC.isLieAbelian.trivial a b
      exact congrArg Subtype.val this
  have hcomm : ∀ a b : H, Commute (ρ a) (ρ b) := fun a b => by
    have hπab : X.lieAction (a : R.complexLieAlgebra) * X.lieAction (b : R.complexLieAlgebra) =
        X.lieAction (b : R.complexLieAlgebra) * X.lieAction (a : R.complexLieAlgebra) := by
      have h := congrArg X.lieAction (hab a b)
      rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h
      exact h
    refine LinearMap.ext fun m => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hρapp, hρapp, hρapp, hρapp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, hπab]
  have hσ : ∀ χ : H → ℂ, 0 < (χ Y).re → ∀ E ∈ weightSpace R.complexLieAlgebra χ, ∀ h : H,
      σ E * ρ h - ρ h * σ E = χ h • σ E := by
    intro χ _ E hE h
    have hbr : ⁅(h : R.complexLieAlgebra), E⁆ = χ h • E := (mem_weightSpace χ E).mp hE h
    have hπ' : X.lieAction (h : R.complexLieAlgebra) * X.lieAction E -
        X.lieAction E * X.lieAction (h : R.complexLieAlgebra) = χ h • X.lieAction E := by
      rw [← Ring.lie_def, ← LieHom.map_lie, hbr, map_smul]
    refine LinearMap.ext fun m => ?_
    change (m ∘ₗ X.lieAction (h : R.complexLieAlgebra)) ∘ₗ X.lieAction E -
        (m ∘ₗ X.lieAction E) ∘ₗ X.lieAction (h : R.complexLieAlgebra) =
      χ h • (m ∘ₗ X.lieAction E)
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_sub,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hπ', LinearMap.comp_smul]
  have hannih : ∀ E : R.complexLieAlgebra, (∀ y ∈ P.complexNilradical,
      ⁅E, y⁆ ∈ P.complexNilradical) → ∀ m ∈ A, σ E m ∈ A := by
    intro E hE m hm
    refine ⟨V''.2.2 E m hm.1, ?_⟩
    change σ E m ∈ N.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [hσapp, LinearMap.comp_apply]
    exact (Submodule.mem_dualAnnihilator m).mp hm.2 _
      (lieAction_mem_nilradicalPower_of_normalizes P X hE k x hx)
  have hρA : ∀ h : H, ∀ m ∈ A, ρ h m ∈ A := fun h => hannih (h : R.complexLieAlgebra) (hHn h)
  have hρB : ∀ h : H, ∀ m ∈ V'.1, ρ h m ∈ V'.1 := fun h m hm => V'.2.2 _ m hm
  have hσA : ∀ E ∈ positiveRootSubmodule H Y, ∀ m ∈ A, σ E m ∈ A :=
    fun E hE => hannih E (hYn E hE)
  have hσB : ∀ E ∈ positiveRootSubmodule H Y, ∀ m ∈ V'.1, σ E m ∈ V'.1 :=
    fun E _ m hm => V'.2.2 E m hm
  have hAB : ¬ A ≤ V'.1 := fun hle => hlV' (hle ⟨hlV'', (Submodule.mem_dualAnnihilator l).mpr
    fun x hx => hk x hx⟩)
  obtain ⟨q, hqA, hqV', lam, hpos, hcart⟩ :=
    exists_rootKernel_eigenvector ρ hcomm σ Y hσ hρA hρB hσA hσB hAB
  -- the right ideal of elements moving `q` into `V'`
  let Rq : Submodule ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :=
    V'.1.comap ((Module.Dual.transpose (R := ℂ)).flip q ∘ₗ π.toLinearMap)
  have hRq : ∀ u, u ∈ Rq ↔ q ∘ₗ π u ∈ V'.1 := fun _ => Iff.rfl
  have hRideal : ∀ r ∈ Rq, ∀ y, r * y ∈ Rq := by
    intro r hr y
    rw [hRq] at hr ⊢
    rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    exact comp_lift_mem_of_isLieStableDual X V'.2.2 y _ hr
  have halg : ∀ c : ℂ, q ∘ₗ algebraMap ℂ (Module.End ℂ X.Space) c = c • q := fun c => by
    ext x
    simp
  have hverma : ∀ r ∈ vermaIdeal H Y lam, q ∘ₗ π r ∈ V'.1 := by
    intro r hr
    have h := mul_mem_of_mem_vermaIdeal Y lam Rq hRideal 1 (fun x hx => ?_) (fun h => ?_) hr
    · rwa [one_mul] at h
    · rw [one_mul, hRq, hπ, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hpos x hx
    · rw [one_mul, hRq, map_sub, hπ, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes,
        LinearMap.comp_sub, halg]
      exact hcart h
  -- the central character of `q`
  let χ : R.envelopingCenter →ₐ[ℂ] ℂ := vermaCharacter hC hY lam
  have hχmem : ∀ z : R.envelopingCenter,
      (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) - algebraMap ℂ _ (χ z) ∈
        vermaIdeal H Y lam := fun z => sub_vermaCharacter_mem hC hY lam z
  have hχC : χ ∈ Cset := by
    intro z hz
    by_contra hne
    have h := hverma _ (hχmem z)
    rw [map_sub, hz, zero_sub, AlgHom.commutes, LinearMap.comp_neg] at h
    rw [halg, neg_mem_iff] at h
    exact hqV' ((Submodule.smul_mem_iff _ hne).mp h)
  have hlam : lam ∈ Lset := Set.mem_biUnion hχC hχmem
  refine ⟨q, hqA.1, hqV', lam H₀, ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨lam, hlam, rfl⟩
  · have h := hcart H₀
    rwa [hρapp, hH₀] at h

/-- **Chain conditions on the Jacquet module from highest weights**: under the hypotheses of
`exists_eigenvalue_finset_of_splitCartan`, the `𝔤_ℂ`-stable subspaces of `X^*[𝔫]` satisfy the
ascending and the descending chain conditions. -/
theorem wellFounded_jacquetSubmodules_of_splitCartan [FiniteDimensional ℂ R.complexLieAlgebra]
    (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (hfg : X.IsFinitelyGenerated)
    (hZ : ∀ x : X.Space, IsEnvelopingCenterFinite R X.lieAction x)
    {H : LieSubalgebra ℂ R.complexLieAlgebra} (hC : IsSplitCartan H)
    (H₀ : H) (hH₀ : (H₀ : R.complexLieAlgebra) = P.regularComplex)
    {Y : H} (hY : IsRealRegular H Y)
    (hHn : ∀ h : H, ∀ y ∈ P.complexNilradical,
      ⁅(h : R.complexLieAlgebra), y⁆ ∈ P.complexNilradical)
    (hYn : ∀ E ∈ positiveRootSubmodule H Y, ∀ y ∈ P.complexNilradical,
      ⁅E, y⁆ ∈ P.complexNilradical)
    (hfin : ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, {lam : H →ₗ[ℂ] ℂ | ∀ z : R.envelopingCenter,
      (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) -
        algebraMap ℂ _ (χ z) ∈ vermaIdeal H Y lam}.Finite) :
    WellFoundedLT (X.JacquetSubmodules P) ∧ WellFoundedGT (X.JacquetSubmodules P) := by
  obtain ⟨S, hS⟩ := exists_eigenvalue_finset_of_splitCartan P X hfg hZ hC H₀ hH₀ hY hHn hYn hfin
  exact wellFounded_jacquetSubmodules_of_eigenvalues P X S hS

end GKModule

end Langlands.RealReductive
