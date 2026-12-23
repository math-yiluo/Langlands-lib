import Langlands.Endoscopy.Rigid.CanonicalExtension.Limit
import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof
import Langlands.FieldTheory.RealAlgebraicClosure

/-! # A cofinal tower of levels over a local field -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section InfSeq

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The open normal subgroups `N₀ ∩ ⋯ ∩ N_m`. -/
def infSeq (N : ℕ → OpenNormalSubgroup G) : ℕ → OpenNormalSubgroup G
  | 0 => N 0
  | m + 1 => infSeq N m ⊓ N (m + 1)

theorem infSeq_succ_le (N : ℕ → OpenNormalSubgroup G) (m : ℕ) :
    (infSeq N (m + 1) : Subgroup G) ≤ infSeq N m :=
  fun _ hx => hx.1

theorem infSeq_le (N : ℕ → OpenNormalSubgroup G) {k m : ℕ} (h : k ≤ m) :
    (infSeq N m : Subgroup G) ≤ N k := by
  induction m with
  | zero =>
    rw [Nat.le_zero.1 h]
    exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact fun x hx => ih (Nat.lt_succ_iff.1 hk) hx.1
    · rw [le_antisymm h hk]
      exact fun x hx => hx.2

/-- A group with finitely many elements has finitely many open normal subgroups. -/
theorem countable_openNormalSubgroup_of_finite [Finite G] : Countable (OpenNormalSubgroup G) := by
  have : Finite (OpenNormalSubgroup G) :=
    Finite.of_injective (fun H : OpenNormalSubgroup G => (H : Set G)) SetLike.coe_injective
  infer_instance

end InfSeq

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The tower of levels `(N₀ ∩ ⋯ ∩ N_m, (m + 1)!)` attached to an enumeration `N` of the open
normal subgroups of `Γ`. -/
def LevelTower.ofSeq (N : ℕ → OpenNormalSubgroup (K ≃ₐ[F] K)) (hN : Function.Surjective N) :
    LevelTower F K where
  level m := ⟨infSeq N m, ⟨(m + 1).factorial, Nat.factorial_pos _⟩⟩
  le_succ m := ⟨infSeq_succ_le N m, Nat.factorial_dvd_factorial (Nat.le_succ _)⟩
  exists_le i := by
    obtain ⟨k, hk⟩ := hN i.subgroup
    refine ⟨max k i.order, ?_, ?_⟩
    · change (infSeq N (max k i.order) : Subgroup (K ≃ₐ[F] K)) ≤ i.subgroup
      rw [← hk]
      exact infSeq_le N (le_max_left _ _)
    · exact Nat.dvd_factorial i.order.pos (by omega)

/-- If `Γ` has countably many open normal subgroups, `𝓘₀` has a cofinal tower. -/
theorem nonempty_levelTower_of_countable [Countable (OpenNormalSubgroup (K ≃ₐ[F] K))] :
    Nonempty (LevelTower F K) := by
  have : Nonempty (OpenNormalSubgroup (K ≃ₐ[F] K)) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => trivial⟩ }⟩
  obtain ⟨N, hN⟩ := exists_surjective_nat (OpenNormalSubgroup (K ≃ₐ[F] K))
  exact ⟨LevelTower.ofSeq N hN⟩

section Galois

variable [IsGalois F K]

/-- An open subgroup of `Γ` is the fixing subgroup of its fixed field. -/
theorem fixingSubgroup_fixedField_openSubgroup (N : OpenSubgroup (K ≃ₐ[F] K)) :
    (IntermediateField.fixedField (N : Subgroup (K ≃ₐ[F] K))).fixingSubgroup = N :=
  InfiniteGalois.fixingSubgroup_fixedField
    (⟨(N : Subgroup (K ≃ₐ[F] K)), N.isClosed⟩ : ClosedSubgroup (K ≃ₐ[F] K))

/-- The fixed field of an open subgroup of `Γ` is finite over `F`. -/
theorem finiteDimensional_fixedField_openSubgroup (N : OpenSubgroup (K ≃ₐ[F] K)) :
    FiniteDimensional F (IntermediateField.fixedField (N : Subgroup (K ≃ₐ[F] K))) := by
  refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
  rw [fixingSubgroup_fixedField_openSubgroup]
  exact N.isOpen

end Galois

/-- Over a nonarchimedean local field of characteristic zero, `Γ` has countably many open normal
subgroups: their fixed fields are finite extensions, and there are finitely many of each degree
inside an algebraic closure. -/
theorem countable_openNormalSubgroup_of_nonarchimedean [IsSepClosure F K] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] :
    Countable (OpenNormalSubgroup (K ≃ₐ[F] K)) := by
  let S : Set (IntermediateField F (AlgebraicClosure F)) := {E | FiniteDimensional F E}
  have hS : S.Countable := by
    refine (Set.countable_iUnion fun d : ℕ =>
      (LocalField.finiteSubextensionsBoundedDegree F d).countable).mono ?_
    intro E hE
    exact Set.mem_iUnion.2 ⟨Module.finrank F E, hE, le_rfl⟩
  have : Countable S := hS.to_subtype
  let φ : K ≃ₐ[F] AlgebraicClosure F := IsAlgClosure.equiv F K (AlgebraicClosure F)
  let ψ : OpenNormalSubgroup (K ≃ₐ[F] K) → S := fun N =>
    ⟨(IntermediateField.fixedField (N : Subgroup (K ≃ₐ[F] K))).map φ.toAlgHom, by
      have := finiteDimensional_fixedField_openSubgroup N.toOpenSubgroup
      exact LinearEquiv.finiteDimensional (IntermediateField.equivMap _ φ.toAlgHom).toLinearEquiv⟩
  refine Function.Injective.countable (f := ψ) fun N₁ N₂ h => ?_
  have h₁ := IntermediateField.map_injective φ.toAlgHom (congrArg Subtype.val h)
  have h₂ := congrArg IntermediateField.fixingSubgroup h₁
  rw [fixingSubgroup_fixedField_openSubgroup N₁.toOpenSubgroup,
    fixingSubgroup_fixedField_openSubgroup N₂.toOpenSubgroup] at h₂
  exact OpenNormalSubgroup.toSubgroup_injective h₂

/-- Over `ℝ` or `ℂ`, the Galois group of a separable closure is finite. -/
theorem finite_gal_of_archimedean [IsSepClosure F K]
    (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) : Finite (K ≃ₐ[F] K) := by
  rcases hF with hR | hC
  · obtain ⟨e⟩ := hR
    have : CharZero F := charZero_of_injective_ringHom e.symm.toRingHom.injective
    have hfr := FieldTheory.finrank_algebraicClosure_of_equiv_real e
    have : FiniteDimensional F (AlgebraicClosure F) :=
      Module.finite_of_finrank_pos (by rw [hfr]; norm_num)
    let φ : K ≃ₐ[F] AlgebraicClosure F := IsAlgClosure.equiv F K (AlgebraicClosure F)
    have : FiniteDimensional F K := LinearEquiv.finiteDimensional φ.symm.toLinearEquiv
    infer_instance
  · obtain ⟨e⟩ := hC
    have : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p _ hirr => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map e.toRingHom)
        (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
      refine ⟨e.symm z, ?_⟩
      have hz' : Polynomial.eval₂ e.toRingHom z p = 0 := by
        rw [← Polynomial.eval_map]; exact hz
      have h := congrArg e.symm.toRingHom hz'
      rw [Polynomial.hom_eval₂, map_zero, RingEquiv.symm_toRingHom_comp_toRingHom] at h
      exact h
    have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := K)).2
    have : Subsingleton (K ≃ₐ[F] K) := ⟨fun σ τ => AlgEquiv.ext fun x => by
      obtain ⟨a, rfl⟩ := hsurj x
      rw [σ.commutes, τ.commutes]⟩
    infer_instance

/-- Over a local field of characteristic zero, `𝓘₀` has a cofinal tower of levels. -/
theorem nonempty_levelTower [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) : Nonempty (LevelTower F K) := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let := v
    let := t
    have : Countable (OpenNormalSubgroup (K ≃ₐ[F] K)) :=
      countable_openNormalSubgroup_of_nonarchimedean
    exact nonempty_levelTower_of_countable
  | archimedean hF =>
    have := finite_gal_of_archimedean (K := K) hF
    have := countable_openNormalSubgroup_of_finite (G := K ≃ₐ[F] K)
    exact nonempty_levelTower_of_countable

end Langlands.Endoscopy.Rigid
