import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionCyclicGaloisCoverSteps
import Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaReduction
import Langlands.Representation.Finite.CyclicTwistAdditive

/-!
# The prime-to-ℓ Euler characteristic formula from four inputs

Let `X` be a proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a
finite field of characteristic `ℓ` different from that of `k`, and `c` a connected finite étale
Galois cover of `U` with group `Q` of order prime to `ℓ`. The target
`TorsionPrimeToCharGaloisCoverStatement` in `TorsionEulerPoincareFormulaSteps` gives the
compactly supported Euler characteristic formula for every finite locally constant étale
sheaf of `Λ`-modules on `U` trivialized by `c`. It adapts the scalar formula Raynaud obtains
by taking `Q`-invariants in the equivariant identity of Lemme 2 (Raynaud 1965, §4, p. 137)
to compact supports over a finite field. This module proves the implication from four
propositions of the Library:

* `TorsionFinitePushforwardStatement` (the finite direct image step, Raynaud §4, Lemme 1) and
  `GaloisCoverInductionStatement` (the induction step, §4, p. 137), both stated in
  `TorsionEulerPoincareFormulaSteps`;
* `CyclicGaloisCoverCompactEulerTwistStatement` (twisting a representation of a cyclic group of
  order prime to `ℓ` by an automorphism does not change `χ_c` of the attached sheaf) and
  `GaloisCoverBoundaryModuleStatement` (the local Galois modules of the sheaf attached to `N` are
  `N`, with the decomposition group acting through a fixed homomorphism to `Q`), both stated in
  `TorsionCyclicGaloisCoverSteps`.

The proof is `torsionPrimeToCharGaloisCover_of_inputs`; the implication is packaged as the
proposition `TorsionPrimeToCharGaloisCoverReductionStatement` and proved by
`torsionPrimeToCharGaloisCoverReduction`.

Route. A sheaf trivialized by `c` is the sheaf `F_M` attached to a finite-dimensional
representation `M` of `Q` (`Scheme.GaloisCover.exists_finiteRing_module_descent`), and the defect
`torsionEulerPoincareDefect` of the formula is additive in `M`
(`torsionEulerPoincareDefect_associatedModule_add`). By Artin's induction theorem for modular
representations (`Langlands.FiniteRep.modularArtinInduction`) it suffices that the defect vanishes
on the representations induced from cyclic subgroups `H` of order prime to `ℓ`; by the induction
step and the finite direct image step, the sheaf attached to `Ind_H^Q N` has vanishing defect if
the sheaf attached to `N` by the cover `c.P → c.P / H` does. For a cyclic group `Q` of order prime
to `ℓ`, the defect is additive in `M`, invariant under twisting `M` by automorphisms of `Q`
(`χ_c` by the first cyclic input; the Swan conductors because the local Galois modules are `M`
through a homomorphism `ψ` independent of `M`, and an automorphism of a cyclic group maps every
subgroup to itself), and vanishes on the permutation representations `Λ[Q ⧸ K]`: by the
induction and direct image steps, these reduce to the sheaf attached to the trivial
representation by a connected cover, the constant sheaf `Λ`, whose Swan conductors vanish by the
second cyclic input. The algebraic statement `Langlands.FiniteRep.cyclicTwistInvariantVanishing`
then shows that the defect vanishes on every finite-dimensional representation.

The order of the general group `Q` being prime to `ℓ` is not used: Artin's induction theorem
already reduces to cyclic subgroups of order prime to `ℓ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

section Swan

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {Λ : Type (u + 1)} [Field Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} [Nonempty U]
  {W : C.Opens} [Nonempty W]
  {𝔮 : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
  {Q : Type u} [Group Q]

/-- The Swan integral `∫_0^∞ log_{|Λ|} (|N| / |N^{ψ(G^v)}|) dv` of a representation `N` of `Q`
over `Λ`, on which the decomposition group `Gal(K(C)^sep / K_𝔮)` acts through
`ψ : Gal(K(C)^sep / K_𝔮) →* Q`, with the upper ramification groups `G^v` of the completion
datum `D`. -/
def representationSwanIntegral (N : Rep.{u + 1} Λ Q)
    (ψ : Gal(SeparableClosure C.functionField/placeDecompositionField C W 𝔮) →* Q)
    (D : PlaceCompletionDatum C W 𝔮) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), Real.logb (Nat.card Λ)
    ((Nat.card N.V : ℝ) / Nat.card {x : N.V //
      ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
        (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v, N.ρ (ψ (D.φ g)) x = x})

/-- If the local Galois module of `F` at `𝔮` is a representation `N` of `Q` with the decomposition
group acting through `ψ`, the Swan conductor of `F` is the Swan integral of `N`. -/
theorem torsionCompletionSwan_eq_representationSwanIntegral
    {F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)} (N : Rep.{u + 1} Λ Q)
    (ψ : Gal(SeparableClosure C.functionField/placeDecompositionField C W 𝔮) →* Q)
    (e : (torsionBoundaryModule Λ F 𝔮).V ≃+ N.V)
    (he : ∀ σ m, e (((torsionBoundaryModule Λ F 𝔮).ρ σ).asHom.hom m) = N.ρ (ψ σ) (e m))
    (D : PlaceCompletionDatum C W 𝔮) :
    torsionCompletionSwan Λ F D = representationSwanIntegral N ψ D := by
  have h1 : Nat.card (torsionBoundaryModule Λ F 𝔮).V = Nat.card N.V := Nat.card_congr e.toEquiv
  have h2 : ∀ v : ℝ, Nat.card {m : (torsionBoundaryModule Λ F 𝔮).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          ((torsionBoundaryModule Λ F 𝔮).ρ (D.φ g)).asHom.hom m = m} =
      Nat.card {x : N.V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          N.ρ (ψ (D.φ g)) x = x} := fun v ↦
    Nat.card_congr (e.toEquiv.subtypeEquiv fun m ↦ forall₂_congr fun g _ ↦ by
      change _ ↔ N.ρ (ψ (D.φ g)) (e m) = e m
      rw [← he]
      exact e.injective.eq_iff.symm)
  simp only [torsionCompletionSwan, representationSwanIntegral, h1, h2]

omit [Group Q] in
/-- For a cyclic group `Q`, a vector is fixed by the images of a subgroup `S` under a
homomorphism `χ` if and only if it is fixed by their images under an automorphism `α` of `Q`:
`α` is a power map. -/
theorem forall_mem_fixed_mulEquiv_iff {Γ : Type*} [Group Γ] [Group Q] [IsCyclic Q]
    {V : Type*} [AddCommMonoid V] [Module Λ V] (ρ : Representation Λ Q V) (S : Subgroup Γ)
    (χ : Γ →* Q) (α : Q ≃* Q) (x : V) :
    (∀ g ∈ S, ρ (α (χ g)) x = x) ↔ ∀ g ∈ S, ρ (χ g) x = x := by
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic α.toMonoidHom
  obtain ⟨m', hm'⟩ := MonoidHom.map_cyclic α.symm.toMonoidHom
  constructor
  · intro h g hg
    have h' := h (g ^ m') (S.zpow_mem hg m')
    rwa [map_zpow, ← hm' (χ g), MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h'
  · intro h g hg
    have hα : α (χ g) = χ (g ^ m) := by
      rw [map_zpow, ← hm (χ g), MulEquiv.coe_toMonoidHom]
    rw [hα]
    exact h _ (S.zpow_mem hg m)

/-- For a cyclic group `Q`, the Swan integral does not change when the representation is
twisted by an automorphism of `Q`. -/
theorem representationSwanIntegral_res [IsCyclic Q] (α : Q ≃* Q) (N : Rep.{u + 1} Λ Q)
    (ψ : Gal(SeparableClosure C.functionField/placeDecompositionField C W 𝔮) →* Q)
    (D : PlaceCompletionDatum C W 𝔮) :
    representationSwanIntegral (Rep.res α.toMonoidHom N) ψ D = representationSwanIntegral N ψ D := by
  have h : ∀ v : ℝ, Nat.card {x : (Rep.res α.toMonoidHom N).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          (Rep.res α.toMonoidHom N).ρ (ψ (D.φ g)) x = x} =
      Nat.card {x : N.V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          N.ρ (ψ (D.φ g)) x = x} := fun v ↦
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl N.V) fun x ↦
      forall_mem_fixed_mulEquiv_iff N.ρ _ (ψ.comp D.φ.toMulEquiv.toMonoidHom) α x)
  simp only [representationSwanIntegral, h]

/-- The Swan integral of a representation on which `Q` acts trivially vanishes. -/
theorem representationSwanIntegral_eq_zero (N : Rep.{u + 1} Λ Q) (hN : ∀ q, N.ρ q = 1)
    (ψ : Gal(SeparableClosure C.functionField/placeDecompositionField C W 𝔮) →* Q)
    (D : PlaceCompletionDatum C W 𝔮) :
    representationSwanIntegral N ψ D = 0 := by
  have h : ∀ v : ℝ, Nat.card {x : N.V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          N.ρ (ψ (D.φ g)) x = x} = Nat.card N.V := fun v ↦
    Nat.card_congr (Equiv.subtypeUnivEquiv fun x g _ ↦ by rw [hN]; rfl)
  have h0 : ∀ a : ℝ, Real.logb (Nat.card Λ) (a / a) = 0 := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · simp [div_self ha]
  simp only [representationSwanIntegral, h, h0, MeasureTheory.integral_zero]

variable (Λ) in
/-- Under `GaloisCoverBoundaryModuleStatement`, for a cyclic group `Q` the Swan conductor of the
sheaf attached to a representation does not change when the representation is twisted by an
automorphism of `Q`. -/
theorem torsionCompletionSwan_associatedModule_res
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) [Finite Q] [IsCyclic Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) (α : Q ≃* Q) (M : Rep.{u + 1} Λ Q)
    (D : PlaceCompletionDatum C W 𝔮) :
    torsionCompletionSwan Λ ((c.associatedModuleFunctorOver Λ).obj (Rep.res α.toMonoidHom M)) D =
      torsionCompletionSwan Λ ((c.associatedModuleFunctorOver Λ).obj M) D := by
  obtain ⟨ψ, hψ⟩ := h3 C U W 𝔮 Q c
  obtain ⟨e₁, he₁⟩ := hψ Λ (Rep.res α.toMonoidHom M)
  obtain ⟨e₂, he₂⟩ := hψ Λ M
  rw [torsionCompletionSwan_eq_representationSwanIntegral _ ψ e₁ he₁,
    torsionCompletionSwan_eq_representationSwanIntegral _ ψ e₂ he₂,
    representationSwanIntegral_res]

variable (Λ) in
/-- Under `GaloisCoverBoundaryModuleStatement`, the Swan conductor of the sheaf attached to the
trivial representation vanishes. -/
theorem torsionCompletionSwan_associatedModule_trivial
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) [Finite Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) (D : PlaceCompletionDatum C W 𝔮) :
    torsionCompletionSwan Λ ((c.associatedModuleFunctorOver Λ).obj (Rep.trivial Λ Q Λ)) D = 0 := by
  obtain ⟨ψ, hψ⟩ := h3 C U W 𝔮 Q c
  obtain ⟨e, he⟩ := hψ Λ (Rep.trivial Λ Q Λ)
  rw [torsionCompletionSwan_eq_representationSwanIntegral _ ψ e he]
  exact representationSwanIntegral_eq_zero _ (fun _ ↦ rfl) ψ D

variable (Λ U) in
/-- `torsionPointSwan` of the sheaf attached to a twisted representation of a cyclic group. -/
theorem torsionPointSwan_associatedModule_res
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) [Finite Q] [IsCyclic Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) (α : Q ≃* Q) (M : Rep.{u + 1} Λ Q) (z : C) :
    torsionPointSwan Λ U ((c.associatedModuleFunctorOver Λ).obj (Rep.res α.toMonoidHom M)) z =
      torsionPointSwan Λ U ((c.associatedModuleFunctorOver Λ).obj M) z := by
  unfold torsionPointSwan
  split
  · exact torsionCompletionSwan_associatedModule_res Λ h3 c α M _
  · rfl

variable (Λ U) in
/-- `torsionPointSwan` of the sheaf attached to the trivial representation vanishes. -/
theorem torsionPointSwan_associatedModule_trivial
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) [Finite Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) (z : C) :
    torsionPointSwan Λ U ((c.associatedModuleFunctorOver Λ).obj (Rep.trivial Λ Q Λ)) z = 0 := by
  unfold torsionPointSwan
  split
  · exact torsionCompletionSwan_associatedModule_trivial Λ h3 c _
  · rfl

end Swan

section Formula

variable (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
  (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]

set_option synthInstance.maxHeartbeats 400000 in
/-- Under `GaloisCoverBoundaryModuleStatement`, the Euler characteristic formula holds for the
sheaf attached to the trivial representation by a finite Galois cover: this sheaf is the
constant sheaf `Λ`, of rank one, and its Swan conductors vanish. -/
theorem torsionEulerPoincareFormulaHolds_associatedModule_trivial
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) {Q : Type u} [Group Q] [Finite Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) :
    TorsionEulerPoincareFormulaHolds k X U Λ
      ((c.associatedModuleFunctorOver Λ).obj (Rep.trivial Λ Q Λ)) := by
  obtain ⟨-, ⟨e⟩⟩ := c.associatedModuleFunctorOver_comparisons Λ
  unfold TorsionEulerPoincareFormulaHolds
  rw [torsionCompactEulerCharacteristic_congr Λ _ e, torsionGenericRank_associatedModule]
  simp only [torsionPointSwan_associatedModule_trivial Λ U h3 c, mul_zero, finsum_zero, sub_zero]
  change _ = (Module.finrank Λ Λ : ℝ) * _
  rw [Module.finrank_self, Nat.cast_one, one_mul]

set_option synthInstance.maxHeartbeats 400000 in
/-- Under the finite direct image step (Raynaud 1965, §4, Lemme 1), the induction step (§4,
p. 137) and `GaloisCoverBoundaryModuleStatement`, the defect of the Euler characteristic formula
vanishes on the sheaf attached by a connected Galois cover with group `Q` to the permutation
representation `Λ[Q ⧸ K]`, for every subgroup `K` of `Q`. -/
theorem torsionEulerPoincareDefect_associatedModule_funRep [Finite Λ]
    (hΛ : ringChar Λ ≠ ringChar k)
    (hb : TorsionFinitePushforwardStatement.{u}) (hc : GaloisCoverInductionStatement.{u})
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) {Q : Type u} [Group Q] [Finite Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) [ConnectedSpace c.P] (K : Subgroup Q) :
    torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj
      (Rep.of (Langlands.GaloisCohomology.funRep (Q ⧸ K) (Representation.trivial Λ Q Λ)))) = 0 := by
  classical
  obtain ⟨Y, _, _, _, f, _, _, _, c', _, hiso⟩ := hc k X U Q c K
  let ι : Rep.of (Langlands.GaloisCohomology.funRep (Q ⧸ K) (Representation.trivial Λ Q Λ)) ≅
      (Rep.indFunctor Λ K.subtype).obj (Rep.trivial Λ K Λ) :=
    (Rep.mkIso (Langlands.FiniteRep.ModularArtin.coindEquivFunRep.{u, u + 1} K (Rep.trivial Λ Q Λ))).symm ≪≫
      (Rep.indCoindIso.{u + 1, u + 1, u} (Rep.res K.subtype (Rep.trivial Λ Q Λ))).symm
  obtain ⟨j⟩ := hiso Λ (Rep.trivial Λ K Λ)
  have : Scheme.IsFiniteLocallyConstantSheaf
      ((c'.associatedModuleFunctorOver Λ).obj (Rep.trivial Λ K Λ)) :=
    isFiniteLocallyConstantSheaf_associatedModule Λ c' (Rep.trivial Λ K Λ)
  have hY := torsionEulerPoincareFormulaHolds_associatedModule_trivial k Y (f.left ⁻¹ᵁ U) Λ h3 c'
  rw [← torsionEulerPoincareFormulaHolds_iff_defect_eq_zero,
    torsionEulerPoincareFormulaHolds_congr k X U Λ
      ((c.associatedModuleFunctorOver Λ).mapIso ι ≪≫ j)]
  exact (hb k X Y f U Λ hΛ _).mp hY

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Euler characteristic formula for sheaves trivialized by a cyclic cover**, from the
finite direct image step, the induction step, `CyclicGaloisCoverCompactEulerTwistStatement` and
`GaloisCoverBoundaryModuleStatement`: for a connected Galois cover with cyclic group `Q` of order
prime to the characteristic of `Λ`, the defect of the formula vanishes on the sheaf attached to
every finite-dimensional representation of `Q`. -/
theorem torsionEulerPoincareDefect_associatedModule_eq_zero_of_isCyclic [Finite Λ]
    (hΛ : ringChar Λ ≠ ringChar k)
    (hb : TorsionFinitePushforwardStatement.{u}) (hc : GaloisCoverInductionStatement.{u})
    (h1 : CyclicGaloisCoverCompactEulerTwistStatement.{u})
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) (Q : Type u) [Group Q] [Finite Q] [IsCyclic Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) [ConnectedSpace c.P]
    (hQ : ¬ ringChar Λ ∣ Nat.card Q) (M : Rep.{u + 1} Λ Q) (hM : FiniteDimensional Λ M.V) :
    torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj M) = 0 := by
  refine Langlands.FiniteRep.cyclicTwistInvariantVanishing.{u, u + 1} Λ Q
    (fun N ↦ torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj N))
    (fun S hS h₂ ↦ torsionEulerPoincareDefect_associatedModule_add k X U Λ hΛ c S hS h₂)
    (fun α N hN ↦ ?_)
    (fun K ↦ torsionEulerPoincareDefect_associatedModule_funRep k X U Λ hΛ hb hc h3 c K) M hM
  simp only [torsionEulerPoincareDefect, h1 k X U Λ hΛ Q c hQ α N hN,
    torsionGenericRank_associatedModule, torsionPointSwan_associatedModule_res Λ U h3 c α N]

end Formula

set_option synthInstance.maxHeartbeats 400000 in
/-- The prime-to-`ℓ` Euler characteristic formula `TorsionPrimeToCharGaloisCoverStatement`
follows from `TorsionFinitePushforwardStatement`, `GaloisCoverInductionStatement`,
`CyclicGaloisCoverCompactEulerTwistStatement` and `GaloisCoverBoundaryModuleStatement`.
The target adapts the consequence of Lemme 2 obtained by taking invariants (Raynaud 1965, §4,
p. 137) to compact supports over a finite field. -/
theorem torsionPrimeToCharGaloisCover_of_inputs
    (hb : TorsionFinitePushforwardStatement.{u}) (hc : GaloisCoverInductionStatement.{u})
    (h1 : CyclicGaloisCoverCompactEulerTwistStatement.{u})
    (h3 : GaloisCoverBoundaryModuleStatement.{u}) :
    TorsionPrimeToCharGaloisCoverStatement.{u} := by
  intro k _ _ X _ _ _ U _ Λ _ _ hΛ Q _ _ c _ _ F _ hF
  obtain ⟨A, ⟨eA⟩⟩ := hF
  obtain ⟨M, ⟨eM⟩⟩ := c.exists_finiteRing_module_descent Λ Q F A ⟨eA⟩
  let φ : Rep.{u + 1} Λ Q → ℝ := fun N ↦
    torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj N)
  have hind : ∀ H : Subgroup Q, IsCyclic H → ¬ ringChar Λ ∣ Nat.card H →
      ∀ N : Rep.{u + 1} Λ H, FiniteDimensional Λ N.V →
        φ ((Rep.indFunctor Λ H.subtype).obj N) = 0 := by
    intro H _ hH N hN
    obtain ⟨Y, _, _, _, f, _, _, _, c', _, hiso⟩ := hc k X U Q c H
    obtain ⟨ι⟩ := hiso Λ N
    have : Finite N.V := Module.finite_of_finite Λ
    have : Scheme.IsFiniteLocallyConstantSheaf ((c'.associatedModuleFunctorOver Λ).obj N) :=
      isFiniteLocallyConstantSheaf_associatedModule Λ c' N
    have hY : TorsionEulerPoincareFormulaHolds k Y (f.left ⁻¹ᵁ U) Λ
        ((c'.associatedModuleFunctorOver Λ).obj N) :=
      (torsionEulerPoincareFormulaHolds_iff_defect_eq_zero k Y (f.left ⁻¹ᵁ U) Λ _).mpr
        (torsionEulerPoincareDefect_associatedModule_eq_zero_of_isCyclic k Y (f.left ⁻¹ᵁ U) Λ hΛ
          hb hc h1 h3 H c' hH N hN)
    rw [← torsionEulerPoincareFormulaHolds_iff_defect_eq_zero,
      torsionEulerPoincareFormulaHolds_congr k X U Λ ι]
    exact (hb k X Y f U Λ hΛ _).mp hY
  have hMfin : FiniteDimensional Λ M.V := by
    have : Scheme.IsFiniteLocallyConstantSheaf ((c.associatedModuleFunctorOver Λ).obj M) :=
      Scheme.IsFiniteLocallyConstantSheaf.of_iso eM.symm
    have : Scheme.IsFiniteSheaf ((Etale.upperStar (ModuleCat.{u + 1} Λ) c.π).obj
        ((c.associatedModuleFunctorOver Λ).obj M)) :=
      Scheme.IsFiniteSheaf.upperStar c.π _
    obtain ⟨⟨eπ⟩, -⟩ := c.associatedModuleFunctorOver_comparisons Λ
    have : Finite ((forget₂ (Rep.{u + 1} Λ Q) (ModuleCat.{u + 1} Λ)).obj M) :=
      Scheme.finite_of_iso_constantSheaf
        (F := (Etale.upperStar (ModuleCat.{u + 1} Λ) c.π).obj
          ((c.associatedModuleFunctorOver Λ).obj M)) (eπ.app M)
    exact Module.Finite.of_finite
  rw [torsionEulerPoincareFormulaHolds_congr k X U Λ eM.symm,
    torsionEulerPoincareFormulaHolds_iff_defect_eq_zero]
  exact Langlands.FiniteRep.modularArtinInduction.{u, u + 1} Λ Q φ
    (fun S hS h₂ ↦ torsionEulerPoincareDefect_associatedModule_add k X U Λ hΛ c S hS h₂)
    hind M hMfin

/-- The finite direct image step, the induction step, twist invariance of `χ_c` for cyclic
covers of order prime to `ℓ`, and the description of the local Galois modules together imply
`TorsionPrimeToCharGaloisCoverStatement`. The target is the compactly supported formula over a
finite field corresponding to the prime-to-`ℓ` consequence of Lemme 2 that Raynaud obtains
by taking invariants (Raynaud 1965, §4, p. 137). -/
def TorsionPrimeToCharGaloisCoverReductionStatement : Prop :=
  TorsionFinitePushforwardStatement.{u} → GaloisCoverInductionStatement.{u} →
    CyclicGaloisCoverCompactEulerTwistStatement.{u} → GaloisCoverBoundaryModuleStatement.{u} →
      TorsionPrimeToCharGaloisCoverStatement.{u}

/-- Proof of `TorsionPrimeToCharGaloisCoverReductionStatement`, by
`torsionPrimeToCharGaloisCover_of_inputs`. -/
theorem torsionPrimeToCharGaloisCoverReduction :
    TorsionPrimeToCharGaloisCoverReductionStatement.{u} :=
  fun hb hc h1 h3 ↦ torsionPrimeToCharGaloisCover_of_inputs hb hc h1 h3

end Langlands.Henniart.Laumon
