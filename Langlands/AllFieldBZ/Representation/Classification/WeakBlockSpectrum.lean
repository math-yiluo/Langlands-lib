import Langlands.AllFieldBZ.Representation.Classification.WeakBlockNecessity
import Langlands.AllFieldBZ.Representation.Jacquet.BlockPowerKernelProof
import Langlands.AllField.Representation.Parabolic.NormalizedJacquetAdmissibilityProof
import Langlands.Analysis.EndomorphismPowerBound

/-! # Spectral bound for strictly contracting block scalars -/
noncomputable section
namespace Langlands.AllFieldBZ.WeakBlock
open Langlands.GeneralLinear Langlands.Parabolic
open scoped NNReal
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData) {n : ℕ}
  (B : GeneralLinear.BlockShape n) {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem admissible (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    letI := T.topology
    IsAdmissible ρ → IsAdmissible (T.normalizedJacquet B ρ) := by
  let := T.topology
  intro hρ
  have h : IsAdmissible (twist (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B))
      (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype))) :=
    Langlands.AllField.Parabolic.normalizedJacquetAdmissibility F.Carrier T B V ρ hρ
  have he : twist (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B))
      (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)) = T.normalizedJacquet B ρ := by
    refine MonoidHom.ext fun m => LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ x
    rw [T.normalizedJacquet_mk]
    change (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B) m : ℂ) •
      leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype) m (B.jacquetMk ρ v) = _
    rw [Langlands.Jacquet.inverseHalfCharacter_apply, leviCoinvariants_mk]
    rfl
  rwa [he] at h

set_option maxHeartbeats 800000 in
theorem norm_eigenvalue_le_sqrt_leviModulus {n : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V] :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hadm : IsAdmissible ρ),
      Classification.WeakJacquetBounds T ρ →
      ∀ (K : OpenSubgroup (GeneralLinear n F.Carrier))
        (hK : IsCompact (K : Set (GeneralLinear n F.Carrier)))
        (B : BlockShape n), B.HasBlockIwahoriFactorization_allFieldBZ T K →
      ∀ a : Fin B.length → F.Carrierˣ, B.IsStrictlyContracting_allFieldBZ T a →
      ∀ (μ : ℂ) (x : fixedVectors ρ K.toSubgroup), x ≠ 0 →
        Langlands.Jacquet.compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) x = μ • x →
        ‖μ‖ ≤ Real.sqrt ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hadm hexp K hK B hfac a hstrict μ x hx hμ
  classical
  have hδpos : 0 < ((T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hspos := Real.sqrt_pos.mpr hδpos
  by_cases hμ0 : μ = 0
  · rw [hμ0, norm_zero]
    exact hspos.le
  have hpow : ∀ r : ℕ,
      (Langlands.Jacquet.compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) ^ r) x = μ ^ r • x := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Module.End.mul_apply, hμ, map_smul, ih, smul_smul, pow_succ, mul_comm]
  -- The image in the upper Jacquet quotient is nonzero.
  have hmk : Langlands.Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) (x : V) ≠ 0 := by
    intro h0
    have hker : x ∈ LinearMap.ker (Langlands.Jacquet.fixedJacquetMap ρ (B.unipotentSubgroup F.Carrier)
        (B.leviSubgroup F.Carrier) (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
        K.toSubgroup) := by
      rw [LinearMap.mem_ker]
      exact Subtype.ext h0
    rw [← Jacquet.blockPowerKernel_eq_jacquetKernel F T B V ρ hadm.1 K hK hfac a hstrict]
      at hker
    have hmono : Monotone (fun r : ℕ => LinearMap.ker
        (Langlands.Jacquet.compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) ^ r)) := by
      intro r s hrs y hy
      rw [LinearMap.mem_ker] at hy ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
      rw [add_comm, pow_add, Module.End.mul_apply, hy, map_zero]
    obtain ⟨r, hr⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hker
    rw [LinearMap.mem_ker, hpow r] at hr
    exact hx ((smul_eq_zero.mp hr).resolve_left (pow_ne_zero r hμ0))
  -- Transfer to the parabolic Jacquet module.
  have hy0 : B.jacquetMk ρ (x : V) ≠ 0 := by
    intro h
    apply hmk
    have h' := congrArg (B.jacquetModuleEquiv ρ) h
    rwa [map_zero, B.jacquetModuleEquiv_mk] at h'
  have hcomp := Jacquet.blockCompressedAction_mk F T n B V ρ hadm.1 K hK hfac a
    hstrict.weak x
  have hmkρ : Langlands.Jacquet.mk ρ (B.unipotentSubgroup F.Carrier)
      (ρ (B.blockScalar F.Carrier a) (x : V)) =
        μ • Langlands.Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) (x : V) := by
    have h1 : Langlands.Jacquet.action ρ (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
        (B.blockScalarInLevi F.Carrier a)
        (Langlands.Jacquet.mk ρ (B.unipotentSubgroup F.Carrier) (x : V)) =
        Langlands.Jacquet.mk ρ (B.unipotentSubgroup F.Carrier)
          (ρ (B.blockScalar F.Carrier a) (x : V)) := rfl
    rw [← h1, ← hcomp, hμ, Submodule.coe_smul, map_smul]
  have hyeig : B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) (x : V)) =
      μ • B.jacquetMk ρ (x : V) := by
    apply (B.jacquetModuleEquiv ρ).injective
    rw [map_smul, B.jacquetModuleEquiv_mk, B.jacquetModuleEquiv_mk]
    exact hmkρ
  obtain ⟨c, hc⟩ : ∃ c : ℂ,
      c = (((NNReal.sqrt (T.leviModulus B (B.blockScalarLevi F.Carrier a) : ℝ≥0) : ℝ) : ℂ))⁻¹ *
        μ := ⟨_, rfl⟩
  let π := (T.normalizedJacquet B ρ).comp (B.blockScalarLevi F.Carrier)
  have hπa : π a (B.jacquetMk ρ (x : V)) = c • B.jacquetMk ρ (x : V) := by
    rw [MonoidHom.comp_apply, T.normalizedJacquet_mk]
    change _ • B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) (x : V)) = _
    rw [hyeig, smul_smul, hc]
  -- A finite-dimensional stable subspace containing the image.
  have hN := admissible T B ρ hadm
  obtain ⟨L, hL⟩ := hN.1 (B.jacquetMk ρ (x : V))
  have : FiniteDimensional ℂ (fixedVectors (T.normalizedJacquet B ρ) L.toSubgroup) := hN.2 L
  obtain ⟨E, hE⟩ : ∃ E : Submodule ℂ (B.JacquetModule ρ),
      E = fixedVectors (T.normalizedJacquet B ρ) L.toSubgroup ⊓
        Module.End.eigenspace (π a) c := ⟨_, rfl⟩
  have hEst : ∀ b, ∀ w ∈ E, π b w ∈ E := by
    intro b w hw
    rw [hE] at hw ⊢
    obtain ⟨hwS, hwE⟩ := Submodule.mem_inf.mp hw
    refine Submodule.mem_inf.mpr
      ⟨?_, ?_⟩
    · intro l
      have hl : T.normalizedJacquet B ρ (l : B.Levi F.Carrier) w = w := hwS l
      have hz := Subgroup.mem_center_iff.mp (B.blockScalarLevi_mem_center F.Carrier b)
        (l : B.Levi F.Carrier)
      change T.normalizedJacquet B ρ (l : B.Levi F.Carrier)
        (T.normalizedJacquet B ρ (B.blockScalarLevi F.Carrier b) w) =
        T.normalizedJacquet B ρ (B.blockScalarLevi F.Carrier b) w
      rw [← Module.End.mul_apply, ← map_mul, hz, map_mul, Module.End.mul_apply, hl]
    rw [Module.End.mem_eigenspace_iff] at hwE ⊢
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hwE,
      map_smul]
  have hxE : B.jacquetMk ρ (x : V) ∈ E := by
    rw [hE]
    exact Submodule.mem_inf.mpr ⟨hL, (Module.End.mem_eigenspace_iff).mpr hπa⟩
  have : FiniteDimensional ℂ E := by
    rw [hE]
    exact Submodule.finiteDimensional_of_le inf_le_left
  have : Nontrivial E := ⟨⟨⟨_, hxE⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩⟩
  -- A common eigenvector and its character.
  let f : (Fin B.length → F.Carrierˣ) → Module.End ℂ E :=
    fun b => (π b).restrict (hEst b)
  have hfc : ∀ b b', Commute (f b) (f b') := by
    intro b b'
    refine LinearMap.ext fun w => Subtype.ext ?_
    change π b (π b' w) =
      π b' (π b w)
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  obtain ⟨w, hw0, hw⟩ := EndomorphismBound.exists_common_eigenvector f hfc
  have hw' : ∀ b, ∃ c' : ℂ, π b (w : B.JacquetModule ρ) =
      c' • (w : B.JacquetModule ρ) := by
    intro b
    obtain ⟨c', hc'⟩ := hw b
    exact ⟨c', congrArg Subtype.val hc'⟩
  have hwne : (w : B.JacquetModule ρ) ≠ 0 := fun h => hw0 (Subtype.ext h)
  obtain ⟨χ, hχ⟩ :=
    EndomorphismBound.exists_character_of_forall_eigen (π) hwne hw'
  -- The character has open kernel.
  let := T.valuativeRel
  let := T.localField
  have hzcont : Continuous (B.blockScalarLevi F.Carrier) :=
    continuous_pi fun j =>
      (GeneralLinear.scalarContinuous (n := B.size j)).continuous.comp (continuous_apply j)
  have hπsmooth : IsSmooth (π) :=
    isSmooth_comp (B.blockScalarLevi F.Carrier) hzcont hN.1
  obtain ⟨U, hU⟩ := hπsmooth (w : B.JacquetModule ρ)
  have hopen : IsOpen (χ.ker : Set (Fin B.length → F.Carrierˣ)) := by
    apply Subgroup.isOpen_mono (H₁ := U.toSubgroup) _ U.isOpen
    intro u hu
    change χ u = 1
    apply Units.ext
    apply smul_left_injective ℂ hwne
    change (χ u : ℂ) • (w : B.JacquetModule ρ) = (1 : ℂ) • (w : B.JacquetModule ρ)
    rw [← hχ, one_smul]
    exact hU ⟨u, hu⟩
  have hle := hexp B χ hopen (isGeneralizedEigencharacter_of_eigenvector π χ hwne hχ) a
    ((weak_iff T B a).mp hstrict.weak)
  have hwE : (w : B.JacquetModule ρ) ∈ fixedVectors (T.normalizedJacquet B ρ) L.toSubgroup ⊓
      Module.End.eigenspace (π a) c := by
    have h := w.property
    subst hE
    exact h
  have hweig : π a (w : B.JacquetModule ρ) =
      c • (w : B.JacquetModule ρ) := Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hwE).2
  have hχa : (χ a : ℂ) = c := by
    apply smul_left_injective ℂ hwne
    change (χ a : ℂ) • (w : B.JacquetModule ρ) = c • (w : B.JacquetModule ρ)
    rw [← hχ, hweig]
  rw [hχa, hc, norm_mul, norm_inv, Real.coe_sqrt, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hspos] at hle
  rwa [inv_mul_le_iff₀ hspos, mul_one] at hle

end Langlands.AllFieldBZ.WeakBlock
