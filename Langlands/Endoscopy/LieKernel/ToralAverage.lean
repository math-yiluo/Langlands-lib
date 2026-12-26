import Langlands.Endoscopy.Weighted.PairedOrbit
import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Langlands.Ngo.Endoscopy.WeylInclusion
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer
import Langlands.Algebra.WeightInvariantForm

/-! # Weyl- and Galois-invariant nondegenerate forms on toral points -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.ToralAverage

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted LocalDuality
open scoped Pointwise

section Lattice

variable {X : Type*} [AddCommGroup X] {K : Type*} [Field K]

/-- The form `(U, V) ↦ ∑_{s ∈ S} U(s) V(s)` on `ℤ`-linear functionals. -/
def sumForm (S : Finset X) : LinearMap.BilinForm K (X →ₗ[ℤ] K) :=
  LinearMap.mk₂ K (fun U V => ∑ s ∈ S, U s * V s)
    (fun U U' V => by simp only [LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c U V => by simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun U V V' => by simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c U V => by
      simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])

theorem sumForm_apply (S : Finset X) (U V : X →ₗ[ℤ] K) :
    sumForm S U V = ∑ s ∈ S, U s * V s := rfl

theorem sumForm_isSymm (S : Finset X) : (sumForm (K := K) S).IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun U V => by
    simp only [sumForm_apply, mul_comm]

/-- Over a field of characteristic zero the form of a spanning set is nondegenerate.
For a `ℚ`-linear functional `φ : K →ₗ[ℚ] ℚ`, let `V` be `φ ∘ U` with values embedded in `K`.
Applying `φ` to the pairing `sumForm S U V` gives `∑ s ∈ S, (φ (U s)) ^ 2` in `ℚ`. -/
theorem sumForm_nondegenerate [CharZero K] {S : Finset X}
    (hS : Submodule.span ℤ (S : Set X) = ⊤) : (sumForm (K := K) S).Nondegenerate := by
  refine Algebra.WeightInvariantForm.nondegenerate_of_separatingLeft (sumForm_isSymm S)
    fun U hU => ?_
  have h0 : ∀ s ∈ S, U s = 0 := by
    intro s hs
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (U s)).1 fun φ => ?_
    let V : X →ₗ[ℤ] K :=
      ((Algebra.linearMap ℚ K).restrictScalars ℤ).comp ((φ.restrictScalars ℤ).comp U)
    have hV := congrArg φ (hU V)
    rw [sumForm_apply, map_sum, map_zero] at hV
    have hsum : ∑ t ∈ S, φ (U t) * φ (U t) = 0 := by
      rw [← hV]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [V, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Algebra.linearMap_apply]
      rw [mul_comm (U t), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_self_nonneg (φ (U t))).1 hsum s hs
    exact mul_self_eq_zero.1 this
  exact LinearMap.ext_on hS fun s hs => by simpa using h0 s hs

/-- A lattice automorphism mapping a finite set into itself permutes it. -/
theorem image_eq [DecidableEq X] {S : Finset X} (a : X ≃ₗ[ℤ] X) (ha : ∀ s ∈ S, a s ∈ S) :
    S.image a = S :=
  Finset.eq_of_subset_of_card_le
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact ha s hs)
    (by rw [Finset.card_image_of_injective _ a.injective])

theorem symm_mem {S : Finset X} (a : X ≃ₗ[ℤ] X) (ha : ∀ s ∈ S, a s ∈ S) :
    ∀ s ∈ S, a.symm s ∈ S := by
  classical
  intro s hs
  rw [← image_eq a ha] at hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
  rwa [LinearEquiv.symm_apply_apply]

/-- The form of a finite set is invariant under the lattice automorphisms preserving it. -/
theorem sumForm_comp {S : Finset X} (a : X ≃ₗ[ℤ] X) (ha : ∀ s ∈ S, a s ∈ S)
    (U V : X →ₗ[ℤ] K) :
    sumForm S (U.comp a.toLinearMap) (V.comp a.toLinearMap) = sumForm S U V := by
  classical
  rw [sumForm_apply, sumForm_apply]
  conv_rhs => rw [← image_eq a ha]
  rw [Finset.sum_image fun x _ y _ h => a.injective h]
  rfl

/-- Moving both arguments by a lattice automorphism preserving `S` and by a field automorphism
of the values moves the form by the field automorphism. -/
theorem sumForm_changePoint {D : Nonstandard.BasedDatum} {F : Type*} [Field F] [Algebra F K]
    {S : Finset D.X} (a : D.X ≃ₗ[ℤ] D.X) (ha : ∀ s ∈ S, a s ∈ S) (σ : K ≃ₐ[F] K)
    (U V : ToralPoint D K) :
    sumForm S (changePoint a σ.toAddEquiv.toAddMonoidHom.toIntLinearMap U)
        (changePoint a σ.toAddEquiv.toAddMonoidHom.toIntLinearMap V) =
      σ (sumForm S U V) := by
  rw [← sumForm_comp a.symm (symm_mem a ha) U V, sumForm_apply, sumForm_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul]
  rfl

end Lattice

section Pinning

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F K G)

/-- The ordinary Galois action on the root datum has finite image. -/
theorem finite_range_galoisAction [IsSepClosure F K] : (Set.range d.galoisAction).Finite := by
  classical
  have hT : IsTorus d.torus.toGrp := ⟨K, inferInstance, inferInstance, d.isSplitTorus⟩
  obtain ⟨E, hE, hfix⟩ :=
    characterLattice.exists_finiteDimensional_galoisRepresentation_eq_self (K := K) d.torus hT
  have key : ∀ σ τ : K ≃ₐ[F] K, (∀ x : E, σ x = τ x) → d.galoisAction σ = d.galoisAction τ := by
    intro σ τ h
    apply RootPairing.Equiv.weightHom_injective
    refine LinearEquiv.ext fun χ => ?_
    have hm : τ⁻¹ * σ ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [AlgEquiv.mul_apply, h ⟨x, hx⟩, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    change characterLattice.galoisRepresentation F K d.torus σ χ =
      characterLattice.galoisRepresentation F K d.torus τ χ
    calc characterLattice.galoisRepresentation F K d.torus σ χ
        = characterLattice.galoisRepresentation F K d.torus (τ * (τ⁻¹ * σ)) χ := by
          rw [mul_inv_cancel_left]
      _ = characterLattice.galoisRepresentation F K d.torus τ
            (characterLattice.galoisRepresentation F K d.torus (τ⁻¹ * σ) χ) := by
          rw [map_mul]
          rfl
      _ = characterLattice.galoisRepresentation F K d.torus τ χ := by rw [hfix _ hm χ]
  have := hE
  let r : (K ≃ₐ[F] K) → (E →ₐ[F] K) := fun σ => σ.toAlgHom.comp E.val
  let g : (E →ₐ[F] K) → d.toSplitPinning.rootDatum.Aut := fun φ =>
    d.galoisAction (Classical.epsilon fun σ => r σ = φ)
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨r σ, key _ _ fun x => ?_⟩
  exact DFunLike.congr_fun (Classical.epsilon_spec (p := fun τ => r τ = r σ) ⟨σ, rfl⟩) x

/-- The group generated by the Weyl group and the Galois image is finite. -/
theorem finite_sup [IsSepClosure F K] :
    ((d.galoisAction.range ⊔ d.toSplitPinning.rootDatum.weylGroup :
      Subgroup d.toSplitPinning.rootDatum.Aut) : Set d.toSplitPinning.rootDatum.Aut).Finite := by
  have := Langlands.Ngo.weylNormal d.toSplitPinning.rootDatum
  have := Langlands.Ngo.finite_weylGroup d.toSplitPinning.rootDatum
  rw [Subgroup.mul_normal, MonoidHom.coe_range]
  exact (finite_range_galoisAction d).mul (Set.toFinite _)

/-- A finite spanning set of characters stable under the Weyl group and the Galois action. -/
theorem exists_stableFinset [IsSepClosure F K] :
    ∃ S : Finset (pinningDatum d).X, Submodule.span ℤ (S : Set (pinningDatum d).X) = ⊤ ∧
      ∀ g ∈ d.galoisAction.range ⊔ d.toSplitPinning.rootDatum.weylGroup,
        ∀ s ∈ S, g.weightEquiv s ∈ S := by
  classical
  obtain ⟨S₀, hS₀⟩ := Module.Finite.fg_top (R := ℤ) (M := (pinningDatum d).X)
  set H := d.galoisAction.range ⊔ d.toSplitPinning.rootDatum.weylGroup
  have hfin : (Set.image2 (fun (g : d.toSplitPinning.rootDatum.Aut) (s : (pinningDatum d).X) =>
      g.weightEquiv s) (H : Set _) (S₀ : Set _)).Finite :=
    (finite_sup d).image2 _ S₀.finite_toSet
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · refine eq_top_iff.2 (hS₀ ▸ Submodule.span_mono fun s hs => ?_)
    exact (Set.Finite.mem_toFinset hfin).2 ⟨1, H.one_mem, s, hs, rfl⟩
  · intro g hg s hs
    obtain ⟨h, hh, t, ht, rfl⟩ := (Set.Finite.mem_toFinset hfin).1 hs
    refine (Set.Finite.mem_toFinset hfin).2 ⟨g * h, H.mul_mem hg hh, t, ht, ?_⟩
    change RootPairing.Equiv.weightHom _ (g * h) t = _
    rw [map_mul]
    rfl

/-- **Invariant toral form.** On the geometric toral points of a Galois pinning there is a
symmetric nondegenerate form invariant under the Weyl group and equivariant for the ordinary
Galois action. -/
theorem exists_toralForm [CharZero K] [IsSepClosure F K] :
    ∃ p : LinearMap.BilinForm K (ToralPoint (pinningDatum d) K), p.IsSymm ∧ p.Nondegenerate ∧
      (∀ (w : d.toSplitPinning.rootDatum.weylGroup) (U V : ToralPoint (pinningDatum d) K),
        p (U.comp w.val.weightEquiv.toLinearMap) (V.comp w.val.weightEquiv.toLinearMap) =
          p U V) ∧
      ∀ (σ : K ≃ₐ[F] K) (U V : ToralPoint (pinningDatum d) K),
        p (changePoint (d.galoisAction σ).weightEquiv σ.toAddEquiv.toAddMonoidHom.toIntLinearMap U)
          (changePoint (d.galoisAction σ).weightEquiv
            σ.toAddEquiv.toAddMonoidHom.toIntLinearMap V) = σ (p U V) := by
  obtain ⟨S, hS, hstab⟩ := exists_stableFinset d
  refine ⟨sumForm S, sumForm_isSymm S, sumForm_nondegenerate hS, fun w U V => ?_,
    fun σ U V => ?_⟩
  · exact sumForm_comp _ (hstab _ (Subgroup.mem_sup_right w.2)) U V
  · exact sumForm_changePoint _ (hstab _ (Subgroup.mem_sup_left ⟨σ, rfl⟩)) σ U V

end Pinning

end Langlands.Endoscopy.LieKernel.ToralAverage
