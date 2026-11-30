import Langlands.BushnellKutzko.NestedStratumGroups
import Langlands.Representation.Clifford.CoinductionEigenvector
import Langlands.BushnellKutzko.ZeroDepthNonCuspidalStepStatement
import Langlands.BushnellKutzko.NestedBetaExtensionInductionStatement
import Langlands.BushnellKutzko.SimpleCharacterTransferReduction
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.ZeroDepthParabolicRefinement
import Langlands.BushnellKutzko.LevelZeroRefinement
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterTransferSequences
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.Representation.Tensor.FiniteProperties

/-!
# The noncuspidal case of the depth-zero step of BK93 (8.1.5), from (5.2.5)

`zeroDepthNonCuspidalStepReduction` derives `ZeroDepthNonCuspidalStepStatement` (Bushnell and
Kutzko 1993, proof of (8.1.5), printed p. 269, with Lemma (8.1.6)) from
`NestedBetaExtensionInductionStatement` (BK93 (5.2.5)). The other inputs are proved: the transfer
of simple characters (BK93 (3.6.1)), the Heisenberg representation (BK93 (5.1.1)), a refinement of
the lattice chain adapted to a proper block parabolic (`exists_zeroDepth_parabolicRefinement`) and
the surjectivity of the layer reduction of `U(𝔅)` (`LatticeChain.layerReduction_surjective`).
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped TensorProduct

namespace Langlands.BushnellKutzko

universe uF uπ

section Representations

variable {G : Type*} [Group G]

/-- Schur's lemma for a finite-dimensional irreducible complex representation. -/
theorem exists_eq_smul_id_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (φ : ρ.IntertwiningMap ρ) : ∃ c : ℂ, φ = c • Representation.IntertwiningMap.id ρ := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective φ
  refine ⟨c, ?_⟩
  rw [← hc]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  rfl

/-- If `ξ` is equivalent to the pullback of an irreducible representation `τ` along a
surjective homomorphism, then a subspace stable under `ξ` is `0` or everything. -/
theorem eq_bot_or_eq_top_of_equiv_comp {H W Y : Type*} [Group H]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    {ξ : Representation ℂ G W} {τ : Representation ℂ H Y} (hτ : τ.IsIrreducible)
    {ψ : G →* H} (hψ : Function.Surjective ψ) (e : Representation.Equiv ξ (τ.comp ψ))
    (Z : Submodule ℂ W) (hZ : ∀ g, ∀ w ∈ Z, ξ g w ∈ Z) : Z = ⊥ ∨ Z = ⊤ := by
  let Z' : Subrepresentation τ :=
    { toSubmodule := Z.comap e.symm.toIntertwiningMap.toLinearMap
      apply_mem_toSubmodule := by
        intro h t ht
        obtain ⟨g, rfl⟩ := hψ h
        have key := Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g t
        simp only [Submodule.mem_comap, Representation.IntertwiningMap.toLinearMap_apply]
          at ht ⊢
        change e.symm.toIntertwiningMap ((τ.comp ψ) g t) ∈ Z
        rw [key]
        exact hZ g _ ht }
  have hmem : ∀ z, e z ∈ Z' ↔ z ∈ Z := by
    intro z
    change e.symm.toIntertwiningMap.toLinearMap (e z) ∈ Z ↔ z ∈ Z
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.symm_apply_apply]
  rcases @IsSimpleOrder.eq_bot_or_eq_top _ _ _ hτ Z' with h | h
  · left
    rw [eq_bot_iff]
    intro z hz
    have h1 : e z ∈ Z' := (hmem z).mpr hz
    rw [h] at h1
    have h2 : e z = 0 := (Submodule.mem_bot ℂ).mp h1
    rw [Submodule.mem_bot]
    simpa using h2
  · right
    rw [eq_top_iff]
    intro z _
    have h1 : e z ∈ Z' := by
      rw [h]
      exact Submodule.mem_top
    exact (hmem z).mp h1

/-- If `f` is a nonzero intertwining map from `κ ⊗ ξ` to `ρ` and every `ξ`-stable subspace
is `0` or everything, then `f (u ⊗ w) ≠ 0` for some `u`, for every nonzero `w`. -/
theorem exists_apply_tmul_ne_zero {V W X : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {κ : Representation ℂ G V} {ξ : Representation ℂ G W} {ρ : Representation ℂ G X}
    (f : (κ.tprod ξ).IntertwiningMap ρ) (hf : f ≠ 0)
    (hξ : ∀ Z : Submodule ℂ W, (∀ g, ∀ w ∈ Z, ξ g w ∈ Z) → Z = ⊥ ∨ Z = ⊤)
    {w : W} (hw : w ≠ 0) : ∃ u, f (u ⊗ₜ w) ≠ 0 := by
  let Z : Submodule ℂ W :=
    ⨅ u : V, LinearMap.ker (f.toLinearMap ∘ₗ TensorProduct.mk ℂ V W u)
  have hZ : ∀ w', w' ∈ Z ↔ ∀ u, f (u ⊗ₜ w') = 0 := by
    intro w'
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
      TensorProduct.mk_apply, Representation.IntertwiningMap.toLinearMap_apply]
  have hstable : ∀ g, ∀ w' ∈ Z, ξ g w' ∈ Z := by
    intro g w' hw'
    rw [hZ] at hw' ⊢
    intro u
    have h1 : u ⊗ₜ[ℂ] ξ g w' = (κ.tprod ξ) g (κ g⁻¹ u ⊗ₜ w') := by
      rw [Representation.tprod_apply, TensorProduct.map_tmul, ← Module.End.mul_apply,
        ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [h1, Representation.IntertwiningMap.isIntertwining, hw', map_zero]
  rcases hξ Z hstable with h | h
  · by_contra hcon
    push Not at hcon
    have : w ∈ Z := (hZ w).mpr hcon
    rw [h, Submodule.mem_bot] at this
    exact hw this
  · exfalso
    apply hf
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro x y
    have hy : y ∈ Z := by rw [h]; exact Submodule.mem_top
    rw [Representation.IntertwiningMap.toLinearMap_apply, (hZ y).mp hy x]
    rfl

end Representations

section Inputs

set_option maxHeartbeats 1600000 in
/-- The geometric input: a refinement of the lattice chain of a simple stratum of depth
zero whose first unit group acts on the layers through the unipotent radical of a proper
block parabolic in one layer and trivially on the others. -/
def ParabolicRefinementInput : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (S : Stratum 𝒪[F] F (Fin n → F))
    (hS : S.IsSimple), S.r = 0 →
    let E := elementAlgebra S.b
    letI : Field E := hS.1.1.fst.toField
    haveI : FiniteDimensional F (Fin n → F) := S.chain.finiteDimensional
    letI : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
    haveI := subfieldIntegers_isDiscreteValuationRing F E
    let L_E := S.chain.subfieldChain E hS.1.1.snd
    ∀ (rank : Fin L_E.period → ℕ)
      (b : ∀ i, Module.Basis (Fin (rank i)) (ResidueField (subfieldIntegers F E))
        (L_E.Layer (i : ℕ)))
      (i0 : Fin L_E.period) (B : GeneralLinear.BlockShape (rank i0)),
      B.parabolic (ResidueField (subfieldIntegers F E)) ≠ ⊤ →
      ∃ T : Stratum 𝒪[F] F (Fin n → F), T.IsSimple ∧ T.r = 0 ∧ T.b = S.b ∧
        S.chain.period < T.chain.period ∧
        (∀ i : ℤ, ∃ j : ℤ, T.chain.lattice j = S.chain.lattice i) ∧
        ∀ u : L_E.unitFiltration 0,
          ((S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0 u :
              (Module.End F (Fin n → F))ˣ) ∈ relativeUnitFiltration T.chain S.b 1) →
          (∀ i, i ≠ i0 → L_E.layerReduction b u i = 1) ∧
          L_E.layerReduction b u i0 ∈ B.unipotentSubgroup (ResidueField (subfieldIntegers F E))

set_option maxHeartbeats 1600000 in
/-- Surjectivity of the layer reduction of `U(𝔅)` for the `𝔬_E`-chain of a simple stratum. -/
def LayerReductionSurjectiveInput : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (S : Stratum 𝒪[F] F (Fin n → F))
    (hS : S.IsSimple),
    let E := elementAlgebra S.b
    letI : Field E := hS.1.1.fst.toField
    haveI : FiniteDimensional F (Fin n → F) := S.chain.finiteDimensional
    letI : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
    haveI := subfieldIntegers_isDiscreteValuationRing F E
    let L_E := S.chain.subfieldChain E hS.1.1.snd
    ∀ (rank : Fin L_E.period → ℕ)
      (b : ∀ i, Module.Basis (Fin (rank i)) (ResidueField (subfieldIntegers F E))
        (L_E.Layer (i : ℕ))),
      Function.Surjective (L_E.layerReduction b)

set_option maxHeartbeats 1600000 in
/-- The refinement of the lattice chain, from `exists_zeroDepth_parabolicRefinement`. -/
theorem parabolicRefinementInput : ParabolicRefinementInput.{uF} := by
  intro F _ _ _ _ n S hS hr E
  let _ : Field E := hS.1.1.fst.toField
  have _ : FiniteDimensional F (Fin n → F) := S.chain.finiteDimensional
  let _ : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have _ := subfieldIntegers_isDiscreteValuationRing F E
  intro L_E rank b i0 B hB
  exact (exists_zeroDepth_parabolicRefinement S hS hr b i0 B hB).elim fun T hT =>
    ⟨T, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.2.1,
      fun u hu => hT.2.2.2.2.2.2.2.2 u hu.2⟩

set_option maxHeartbeats 1600000 in
/-- The surjectivity of the layer reduction, from `LatticeChain.layerReduction_surjective`. -/
theorem layerReductionSurjectiveInput : LayerReductionSurjectiveInput.{uF} := by
  intro F _ _ _ _ n S hS E
  let _ : Field E := hS.1.1.fst.toField
  have _ : FiniteDimensional F (Fin n → F) := S.chain.finiteDimensional
  let _ : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have _ := subfieldIntegers_isDiscreteValuationRing F E
  intro L_E rank b
  exact L_E.layerReduction_surjective b

end Inputs

section Containment

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [IsNonarchimedeanLocalField F] in
/-- A character of `H^1(β, 𝔄)` in `C(𝔄, 0, β)` contained in `π`, for a simple stratum with
`r = 0`, shows that `π` contains a simple character of that stratum. -/
theorem containsSimpleCharacter_of_r_eq_zero {ψF : AddChar F ℂ}
    {π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F)} (T : Stratum 𝒪[F] F (Fin n → F))
    (hT0 : T.r = 0) (hT : T.IsSimple) (q : T.DefiningSequenceChoice)
    {θ : simpleHGroup T.chain T.n T.b q.tail 1 →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψF T.chain T.n T.b q.tail 0) (hc : ContainsAutCharacter π θ) :
    ContainsSimpleCharacter ψF π T := by
  obtain ⟨L, n', r, β, hlt, hval⟩ := T
  dsimp only at hT0
  subst hT0
  exact ⟨hT, le_rfl, q, θ, hθ, hc⟩

end Containment

set_option maxHeartbeats 1600000 in
/-- **BK93 (8.1.5), noncuspidal case, with Lemma (8.1.6)**, from the transfer of simple
characters, the nested `β`-extension statement, a parabolic refinement of the lattice chain
and the surjectivity of the layer reduction. -/
theorem zeroDepthNonCuspidalStep_of_inputs
    (hTransfer : SimpleCharacterTransferStatement.{uF, uF})
    (hNested : NestedBetaExtensionInductionStatement.{uF, uF, 0, 0, 0})
    (hGeom : ParabolicRefinementInput.{uF}) (hSurj : LayerReductionSurjectiveInput.{uF}) :
    ZeroDepthNonCuspidalStepStatement.{uF, uπ} := by
  intro F _ _ _ _ n ψF hψ π S hS q h0 E L_E J J₁ ι toGL θ hθ dη η hη dκ κ hκ dξ ξ _hξs hξ1
    rank dim b σ hσ he hcusp hf
  classical
  let : Field E := hS.1.1.fst.toField
  have : FiniteDimensional F (Fin n → F) := S.chain.finiteDimensional
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have := subfieldIntegers_isDiscreteValuationRing F E
  obtain ⟨e⟩ := he
  obtain ⟨f, hf0⟩ := hf
  obtain ⟨i0, hi0⟩ := hcusp
  obtain ⟨B, hB, v0, hv0fix, hv0⟩ : ∃ B : GeneralLinear.BlockShape (rank i0),
      B.parabolic (ResidueField (subfieldIntegers F E)) ≠ ⊤ ∧ ∃ v0 : Fin (dim i0) → ℂ,
        (∀ u ∈ B.unipotentSubgroup (ResidueField (subfieldIntegers F E)), σ i0 u v0 = v0) ∧
          v0 ≠ 0 := by
    unfold FiniteGeneralLinear.IsCuspidal at hi0
    push Not at hi0
    exact hi0
  obtain ⟨T, hTs, hT0, hTb, hper, hnest, hlayer⟩ := hGeom F n S hS h0 rank b i0 B hB
  refine ⟨T, hT0, hper, ?_⟩
  obtain ⟨q', -, -⟩ := Stratum.exists_exact_definingSequenceChoice pureStratumSimpleApproximation T hTs
  -- the transferred simple character
  obtain ⟨θ₂, ⟨hθ₂, hagree⟩, -⟩ := hTransfer F (Fin n → F) ψF hψ S T 0 0 hTb.symm
    (by exact_mod_cast h0) (by exact_mod_cast hT0) hS hTs q q' (by simp) θ hθ
  -- a Heisenberg representation over it
  obtain ⟨⟨d₂, η₂, hη₂⟩, -, hscal⟩ := heisenbergRepresentation_of.{uF, uF, 0, 0, 0}
    simpleCharacterPairing simpleCharacterIntertwining simpleStratumGroupProperties
    F (Fin n → F) ψF hψ T hT0 hTs q' θ₂ hθ₂
  have hη₂θ := (hscal (Fin d₂ → ℂ) η₂ hη₂).1
  -- the nested `β`-extension and the equivalence of induced representations
  obtain ⟨κ₂, hκ₂, hEquiv⟩ := hNested F (Fin n → F) ψF hψ S T hTb h0 hT0 hS hTs hnest q q'
    θ hθ θ₂ hθ₂ hagree (Fin dη → ℂ) η hη (Fin d₂ → ℂ) η₂ hη₂ (Fin dκ → ℂ) κ hκ
  have hPJ := relativeUnitFiltration_sup_simpleJGroup_le_simpleJ hnest S.n S.b q.tail
  have hPΓ := relativeUnitFiltration_sup_simpleJGroup_le_sup_unitFiltration hnest S.n S.b q.tail
  have hJΓ : simpleJ T.chain T.n T.b q'.tail ≤
      relativeUnitFiltration T.chain S.b 0 ⊔ T.chain.unitFiltration 1 := by
    rw [← hTb]
    exact simpleJ_le_relativeUnitFiltration_sup T hT0 hTs q'
  obtain ⟨Eqv⟩ := hEquiv hPJ hPΓ hJΓ
  -- the groups
  let Γ : Subgroup (Module.End F (Fin n → F))ˣ :=
    relativeUnitFiltration T.chain S.b 0 ⊔ T.chain.unitFiltration 1
  let P : Subgroup (Module.End F (Fin n → F))ˣ :=
    relativeUnitFiltration T.chain S.b 0 ⊔ simpleJGroup S.chain S.n S.b q.tail 1
  have hKΓ : T.chain.unitFiltration 1 ≤ Γ := le_sup_right
  have hBJ : relativeUnitFiltration T.chain S.b 0 ≤ simpleJ T.chain T.n T.b q'.tail := by
    rw [← hTb]
    exact relativeUnitFiltration_le_simpleJ T.chain T.n T.b q'.tail
  have hΓmul : ∀ γ ∈ Γ, ∃ k ∈ T.chain.unitFiltration 1,
      ∃ c ∈ relativeUnitFiltration T.chain S.b 0, γ = k * c := by
    intro γ hγ
    have hγ' : γ ∈ (Γ : Set (Module.End F (Fin n → F))ˣ) := hγ
    rw [coe_relativeUnitFiltration_sup_unitFiltration_one] at hγ'
    obtain ⟨k, hk, c, hc, rfl⟩ := hγ'
    exact ⟨k, hk, c, hc, rfl⟩
  have hPidx : P.relIndex (T.chain.unitFiltration 1) ≠ 0 := by
    obtain ⟨k, hk, hle⟩ :=
      exists_unitFiltration_le_simpleJGroup_of_refinement hψ hnest S.n S.b q.tail hθ
    exact relIndex_unitFiltration_one_ne_zero_of_le hk (hle.trans le_sup_right)
  have hJidx : (simpleJ T.chain T.n T.b q'.tail).relIndex Γ ≠ 0 := by
    refine relIndex_ne_zero_of_forall_mul hKΓ (fun γ hγ => ?_) ?_
    · obtain ⟨k, hk, c, hc, rfl⟩ := hΓmul γ hγ
      exact ⟨k, hk, c, hBJ hc, rfl⟩
    · obtain ⟨k, hk, hle⟩ :=
        exists_unitFiltration_le_simpleHGroup_one hψ T.chain T.n T.b q'.tail hθ₂
      exact relIndex_unitFiltration_one_ne_zero_of_le hk (hle.trans
        ((simpleHGroup_le_simpleJGroup _ _ _ _ 1).trans (simpleJGroup_one_le_simpleJ _ _ _ _)))
  have : ((P.subgroupOf Γ).subgroupOf ((T.chain.unitFiltration 1).subgroupOf Γ)).FiniteIndex :=
    ⟨by
      change Subgroup.relIndex _ _ ≠ 0
      rw [Subgroup.relIndex_subgroupOf hKΓ]
      exact hPidx⟩
  have : ((simpleJ T.chain T.n T.b q'.tail).subgroupOf Γ).FiniteIndex := ⟨hJidx⟩
  -- the vector `w` of `ξ`
  have hnt : ∀ i, Nontrivial (Fin (dim i) → ℂ) := fun i => by
    have := (Representation.irreducible_iff_isSimpleModule_asModule (σ i)).mp (hσ i)
    exact IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (GeneralLinear (rank i) (ResidueField (subfieldIntegers F E))))
      (σ i).asModule
  choose w₀ hw₀ using fun i => @exists_ne _ (hnt i) (0 : Fin (dim i) → ℂ)
  let wv : ∀ i, Fin (dim i) → ℂ := Function.update w₀ i0 v0
  have hwv : ∀ i, wv i ≠ 0 := by
    intro i
    by_cases hi : i = i0
    · rw [hi]
      simpa [wv] using hv0
    · simpa [wv, Function.update_of_ne hi] using hw₀ i
  let t₀ : PiTensorProduct ℂ (fun i => Fin (dim i) → ℂ) := PiTensorProduct.tprod ℂ wv
  let w : Fin dξ → ℂ := e.symm t₀
  have hw : w ≠ 0 := by
    intro h
    apply tprod_ne_zero_of_forall_ne_zero wv hwv
    have h' : e.symm t₀ = e.symm 0 := by rw [map_zero]; exact h
    exact e.symm.toLinearEquiv.injective h'
  have hfixt : ∀ u : L_E.unitFiltration 0,
      ((S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0 u :
          (Module.End F (Fin n → F))ˣ) ∈ relativeUnitFiltration T.chain S.b 1) →
      (((PiTensorProduct.mapMonoidHom (R := ℂ) (s := fun i => Fin (dim i) → ℂ)).comp
          (MonoidHom.piMap σ)).comp (L_E.layerReduction b)) u t₀ = t₀ := by
    intro u hu
    obtain ⟨hne, hi0'⟩ := hlayer u hu
    change PiTensorProduct.map (fun i => σ i (L_E.layerReduction b u i))
      (PiTensorProduct.tprod ℂ wv) = PiTensorProduct.tprod ℂ wv
    rw [PiTensorProduct.map_tprod]
    congr 1
    funext i
    by_cases hi : i = i0
    · rw [hi]
      simp only [wv, Function.update_self]
      exact hv0fix _ hi0'
    · rw [hne i hi, map_one, Module.End.one_apply]
  have hξfix : ∀ g : J, (g : (Module.End F (Fin n → F))ˣ) ∈ relativeUnitFiltration T.chain S.b 1 →
      ξ g w = w := by
    intro g hg
    have hg0 : (g : (Module.End F (Fin n → F))ˣ) ∈ relativeUnitFiltration S.chain S.b 0 :=
      relativeUnitFiltration_zero_le_of_refinement hnest S.b
        ⟨hg.1, T.chain.unitFiltration_antitone (Nat.zero_le 1) hg.2⟩
    let u := (S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0).symm
      ⟨g, hg0⟩
    have hιu : ι u = g := by
      apply Subtype.ext
      have h := congrArg Subtype.val
        ((S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b)
          0).apply_symm_apply ⟨g, hg0⟩)
      exact h
    have hu : ((S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0 u :
        (Module.End F (Fin n → F))ˣ) ∈ relativeUnitFiltration T.chain S.b 1) := by
      simpa [u] using hg
    have key := Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap u t₀
    calc ξ g w = ξ (ι u) (e.symm t₀) := by rw [hιu]
      _ = e.symm.toIntertwiningMap ((((PiTensorProduct.mapMonoidHom (R := ℂ)
            (s := fun i => Fin (dim i) → ℂ)).comp (MonoidHom.piMap σ)).comp
            (L_E.layerReduction b)) u t₀) := key.symm
      _ = e.symm t₀ := congrArg e.symm.toIntertwiningMap (hfixt u hu)
  -- irreducibility of the tensor product of the layer representations
  have hτ : Representation.IsIrreducible
      (((PiTensorProduct.mapMonoidHom (R := ℂ) (s := fun i => Fin (dim i) → ℂ)).comp
        (MonoidHom.piMap σ)) : Representation ℂ _ _) := by
    have : ∀ i, (σ i).IsIrreducible := hσ
    exact FiniteTensor.isIrreducible_external σ
      (fun i φ => exists_eq_smul_id_of_isIrreducible (σ i) φ)
  have hξirr : ∀ Z : Submodule ℂ (Fin dξ → ℂ), (∀ g, ∀ w' ∈ Z, ξ g w' ∈ Z) →
      Z = ⊥ ∨ Z = ⊤ := fun Z hZ =>
    eq_bot_or_eq_top_of_equiv_comp hτ (hSurj F n S hS rank b) e Z fun g w' hw' => hZ _ w' hw'
  obtain ⟨u₀, hu₀⟩ := exists_apply_tmul_ne_zero f hf0 hξirr hw
  -- the map `φ` and its intertwining property
  let φ : (Fin dκ → ℂ) →ₗ[ℂ] π :=
    f.toLinearMap ∘ₗ (TensorProduct.mk ℂ (Fin dκ → ℂ) (Fin dξ → ℂ)).flip w
  have hφ0 : φ ≠ 0 := by
    intro h
    apply hu₀
    have := LinearMap.congr_fun h u₀
    exact this
  let κP : Representation ℂ (P.subgroupOf Γ) (Fin dκ → ℂ) :=
    (κ.comp (Subgroup.inclusion hPJ)).comp (Subgroup.subgroupOfEquivOfLe hPΓ).toMonoidHom
  let κJ : Representation ℂ ((simpleJ T.chain T.n T.b q'.tail).subgroupOf Γ) (Fin d₂ → ℂ) :=
    κ₂.comp (Subgroup.subgroupOfEquivOfLe hJΓ).toMonoidHom
  let ρ : Representation ℂ Γ π :=
    π.representation.comp ((Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom :
      (Module.End F (Fin n → F))ˣ →* GeneralLinear n F).comp Γ.subtype)
  have hφ : ∀ x : P.subgroupOf Γ, (x : Γ) ∈ (T.chain.unitFiltration 1).subgroupOf Γ →
      ∀ u, φ (κP x u) = ρ x (φ u) := by
    intro x hxK u
    have hxP : ((x : Γ) : (Module.End F (Fin n → F))ˣ) ∈ P := Subgroup.mem_subgroupOf.mp x.2
    have hxU : ((x : Γ) : (Module.End F (Fin n → F))ˣ) ∈ T.chain.unitFiltration 1 :=
      Subgroup.mem_subgroupOf.mp hxK
    obtain ⟨c, hc, j, hj, hcj⟩ := exists_mul_of_mem_sup_simpleJGroup S h0 hS q hnest hxP hxU
    let gJ : J := ⟨((x : Γ) : (Module.End F (Fin n → F))ˣ), hPJ hxP⟩
    have hcJ : c ∈ J := relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail
      (relativeUnitFiltration_zero_le_of_refinement hnest S.b
        ⟨hc.1, T.chain.unitFiltration_antitone (Nat.zero_le 1) hc.2⟩)
    have hjJ : j ∈ J := simpleJGroup_one_le_simpleJ _ _ _ _ hj
    have hξx : ξ gJ w = w := by
      have hsplit : gJ = ⟨c, hcJ⟩ * ⟨j, hjJ⟩ := Subtype.ext hcj
      rw [hsplit, map_mul, Module.End.mul_apply, hξ1 ⟨j, hjJ⟩ hj, Module.End.one_apply]
      exact hξfix ⟨c, hcJ⟩ hc
    change f (κ gJ u ⊗ₜ w) = π.representation (toGL gJ) (f (u ⊗ₜ w))
    calc f (κ gJ u ⊗ₜ w) = f (κ gJ u ⊗ₜ ξ gJ w) := by rw [hξx]
      _ = f ((κ.tprod ξ) gJ (u ⊗ₜ w)) := by
        rw [Representation.tprod_apply, TensorProduct.map_tmul]
      _ = π.representation (toGL gJ) (f (u ⊗ₜ w)) :=
        Representation.IntertwiningMap.isIntertwining _ _ f gJ (u ⊗ₜ w)
  -- the eigenvector
  let H₀ := (simpleHGroup T.chain T.n T.b q'.tail 1).subgroupOf Γ
  have hHJ : H₀ ≤ (simpleJ T.chain T.n T.b q'.tail).subgroupOf Γ := fun x hx =>
    Subgroup.mem_subgroupOf.mpr ((simpleHGroup_le_simpleJGroup _ _ _ _ 1).trans
      (simpleJGroup_one_le_simpleJ _ _ _ _) (Subgroup.mem_subgroupOf.mp hx))
  have hHK : H₀ ≤ (T.chain.unitFiltration 1).subgroupOf Γ := fun x hx =>
    Subgroup.mem_subgroupOf.mpr ((simpleHGroup_le_simpleJGroup _ _ _ _ 1).trans
      (simpleJGroup_le_unitFiltration _ _ _ _ 1) (Subgroup.mem_subgroupOf.mp hx))
  let χ : H₀ → ℂ := fun h => (θ₂ ⟨((h : Γ) : (Module.End F (Fin n → F))ˣ),
    Subgroup.mem_subgroupOf.mp h.2⟩ : ℂ)
  have hχ : ∀ h : H₀, κJ ⟨h, hHJ h.2⟩ = χ h • (1 : Module.End ℂ (Fin d₂ → ℂ)) := by
    intro h
    have hh : ((h : Γ) : (Module.End F (Fin n → F))ˣ) ∈
        simpleHGroup T.chain T.n T.b q'.tail 1 := Subgroup.mem_subgroupOf.mp h.2
    have h1 := DFunLike.congr_fun hκ₂
      ⟨((h : Γ) : (Module.End F (Fin n → F))ˣ), simpleHGroup_le_simpleJGroup _ _ _ _ 1 hh⟩
    have h2 := hη₂θ ⟨((h : Γ) : (Module.End F (Fin n → F))ˣ), hh⟩
    exact h1.trans h2
  have hΓKJ : ∀ γ : Γ, ∃ k ∈ (T.chain.unitFiltration 1).subgroupOf Γ,
      ∃ j ∈ (simpleJ T.chain T.n T.b q'.tail).subgroupOf Γ, γ = k * j := by
    intro γ
    obtain ⟨k, hk, c, hc, hkc⟩ := hΓmul γ γ.2
    refine ⟨⟨k, hKΓ hk⟩, Subgroup.mem_subgroupOf.mpr hk, ⟨c, (le_sup_left : relativeUnitFiltration T.chain S.b 0 ≤ Γ) hc⟩,
      Subgroup.mem_subgroupOf.mpr (hBJ hc), Subtype.ext hkc⟩
  obtain ⟨v, hv0, hv⟩ := Langlands.Clifford.exists_eigenvector_of_coind_equiv
    (P := P.subgroupOf Γ) (J := (simpleJ T.chain T.n T.b q'.tail).subgroupOf Γ)
    (K := (T.chain.unitFiltration 1).subgroupOf Γ) (κP := κP) (κJ := κJ) (ρ := ρ)
    Eqv hΓKJ H₀ hHJ hHK χ hχ φ hφ0 hφ
  refine containsSimpleCharacter_of_r_eq_zero T hT0 hTs q' hθ₂ ⟨v, hv0, fun u => ?_⟩
  have huΓ : (u : (Module.End F (Fin n → F))ˣ) ∈ Γ :=
    hKΓ ((simpleHGroup_le_simpleJGroup _ _ _ _ 1).trans
      (simpleJGroup_le_unitFiltration _ _ _ _ 1) u.2)
  exact hv ⟨⟨u, huΓ⟩, Subgroup.mem_subgroupOf.mpr u.2⟩

/-- The noncuspidal case of BK93 (8.1.5), with Lemma (8.1.6), follows from the nested-order
transport of `β`-extensions (BK93 (5.2.5)), used for complex representations on spaces
`Fin d → ℂ` and with the vector space `Fin n → F`. -/
def ZeroDepthNonCuspidalStepReductionStatement : Prop :=
  NestedBetaExtensionInductionStatement.{uF, uF, 0, 0, 0} →
    ZeroDepthNonCuspidalStepStatement.{uF, uπ}

/-- The reduction of the noncuspidal case of BK93 (8.1.5) to BK93 (5.2.5). -/
theorem zeroDepthNonCuspidalStepReduction :
    ZeroDepthNonCuspidalStepReductionStatement.{uF, uπ} := fun hNested =>
  zeroDepthNonCuspidalStep_of_inputs
    (simpleCharacterTransferReduction pureStratumSimpleApproximation simpleStratumGroupProperties
      simpleCharacterRestrictionTheorem simpleCharacterChoice)
    hNested parabolicRefinementInput layerReductionSurjectiveInput

end Langlands.BushnellKutzko
