import Langlands.BaseChange.AuxiliarySupercuspidalCoefficient
import Langlands.Group.GL.Blocks
import Langlands.BaseChange.Norm

/-!
# Supercuspidal coefficients under automorphisms of `GL_N`

Let `θ` be a group automorphism of `GL_N(K)` which is a homeomorphism and preserves the
standard block unipotent subgroups. Composing a representation with `θ` preserves
smoothness, irreducibility, admissibility and the vanishing of Jacquet modules; so
`f ∘ θ` is a supercuspidal matrix coefficient whenever `f` is. This applies to the entrywise
action of a field automorphism, used for the Galois sum in the auxiliary test of
`AuxiliaryMatchingAssembly`, a variant of the test of Henniart–Herb, *Automorphic induction for
GL(n)*, Appendix A.2 (printed p. 186).
-/

noncomputable section

namespace Langlands.BaseChange.ResidueRigidity

open Langlands.GeneralLinear

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

section Comp

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  (θ : GeneralLinear N K ≃* GeneralLinear N K) (hθ : Continuous θ)
  (hθ' : Continuous θ.symm) (ρ : Representation ℂ (GeneralLinear N K) V)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Subrepresentations of `ρ ∘ θ` and of `ρ` are the same submodules. -/
def subrepresentationCompEquiv :
    Subrepresentation (ρ.comp θ.toMonoidHom) ≃o
      Subrepresentation ρ where
  toFun W := ⟨W.toSubmodule, fun g v hv => by
    have := W.apply_mem_toSubmodule (θ.symm g) hv
    simpa using this⟩
  invFun W := ⟨W.toSubmodule, fun g v hv => W.apply_mem_toSubmodule (θ g) hv⟩
  left_inv W := rfl
  right_inv W := rfl
  map_rel_iff' := Iff.rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem isIrreducible_comp (h : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (ρ.comp θ.toMonoidHom) :=
  (OrderIso.isSimpleOrder_iff (subrepresentationCompEquiv θ ρ)).2 h

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
include hθ in
theorem isSmoothVector_comp {v : V} (hv : IsSmoothVector ρ v) :
    IsSmoothVector (ρ.comp θ.toMonoidHom) v := by
  obtain ⟨M, hM⟩ := hv
  refine ⟨⟨M.toSubgroup.comap θ.toMonoidHom, M.isOpen.preimage hθ⟩, ?_⟩
  rw [fixedVectors, Representation.mem_invariants] at hM ⊢
  rintro ⟨k, hk⟩
  exact hM ⟨θ k, hk⟩

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem fixedVectors_comp (M : OpenSubgroup (GeneralLinear N K)) :
    fixedVectors (ρ.comp θ.toMonoidHom) M.toSubgroup =
      fixedVectors ρ (M.toSubgroup.map θ.toMonoidHom) := by
  ext v
  rw [fixedVectors, fixedVectors, Representation.mem_invariants,
    Representation.mem_invariants]
  constructor
  · rintro h ⟨k, hk⟩
    obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
    exact h ⟨k', hk'⟩
  · rintro h ⟨k, hk⟩
    exact h ⟨θ k, Subgroup.mem_map.2 ⟨k, hk, rfl⟩⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem coinvariantsKer_comp (M : Subgroup (GeneralLinear N K)) :
    Representation.Coinvariants.ker ((ρ.comp θ.toMonoidHom).comp M.subtype) =
      Representation.Coinvariants.ker (ρ.comp (M.map θ.toMonoidHom).subtype) := by
  unfold Representation.Coinvariants.ker
  congr 1
  ext x
  constructor
  · rintro ⟨⟨n, v⟩, rfl⟩
    exact ⟨(⟨θ n, Subgroup.mem_map.2 ⟨n, n.2, rfl⟩⟩, v), rfl⟩
  · rintro ⟨⟨⟨n', hn'⟩, v⟩, rfl⟩
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.1 hn'
    exact ⟨(⟨n, hn⟩, v), rfl⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem subsingleton_coinvariants_comp (M : Subgroup (GeneralLinear N K))
    (h : Subsingleton (Jacquet.Coinvariants ρ (M.map θ.toMonoidHom))) :
    Subsingleton (Jacquet.Coinvariants (ρ.comp θ.toMonoidHom) M) := by
  unfold Jacquet.Coinvariants Representation.Coinvariants at *
  rw [coinvariantsKer_comp]
  exact h

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem map_conjugateUnipotent
    (hU : ∀ (B : BlockShape N) (x : GeneralLinear N K),
      θ x ∈ B.unipotentSubgroup K ↔ x ∈ B.unipotentSubgroup K)
    (B : BlockShape N) (g : GeneralLinear N K) :
    (B.conjugateUnipotent g).map θ.toMonoidHom = B.conjugateUnipotent (θ g) := by
  ext y
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨θ u, (hU B u).2 hu, ?_⟩
    simp [MulAut.conj_apply, map_mul, map_inv]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨g * θ.symm u * g⁻¹, ⟨θ.symm u, (hU B _).1 (by simpa using hu), rfl⟩, ?_⟩
    simp [MulAut.conj_apply, map_mul, map_inv]

include hθ hθ' in
omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem isSupercuspidal_comp
    (hU : ∀ (B : BlockShape N) (x : GeneralLinear N K),
      θ x ∈ B.unipotentSubgroup K ↔ x ∈ B.unipotentSubgroup K)
    (hsc : GeneralLinear.IsSupercuspidal ρ) :
    GeneralLinear.IsSupercuspidal (ρ.comp θ.toMonoidHom) := by
  obtain ⟨⟨hsm, hfin⟩, hjac⟩ := hsc
  refine ⟨⟨fun v => isSmoothVector_comp θ hθ ρ (hsm v), fun M => ?_⟩, fun B hB g => ?_⟩
  · rw [fixedVectors_comp]
    have hopen : IsOpen ((M.toSubgroup.map θ.toMonoidHom : Subgroup (GeneralLinear N K)) :
        Set (GeneralLinear N K)) := by
      have : ((M.toSubgroup.map θ.toMonoidHom : Subgroup (GeneralLinear N K)) :
          Set (GeneralLinear N K)) = θ.symm ⁻¹' (M : Set (GeneralLinear N K)) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hy
          exact ⟨θ.symm y, hy, by simp⟩
      rw [this]
      exact M.isOpen.preimage hθ'
    exact hfin ⟨M.toSubgroup.map θ.toMonoidHom, hopen⟩
  · apply subsingleton_coinvariants_comp
    rw [map_conjugateUnipotent θ hU]
    exact hjac B hB (θ g)

end Comp

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- **Composition with automorphisms.** If `θ` is a homeomorphic automorphism of `GL_N(K)`
preserving the standard block unipotent subgroups, then `f ∘ θ` is a supercuspidal matrix
coefficient whenever `f` is. -/
theorem isSupercuspidalCoefficient_comp (θ : GeneralLinear N K ≃* GeneralLinear N K)
    (hθ : Continuous θ) (hθ' : Continuous θ.symm)
    (hU : ∀ (B : BlockShape N) (x : GeneralLinear N K),
      θ x ∈ B.unipotentSubgroup K ↔ x ∈ B.unipotentSubgroup K)
    {f : GeneralLinear N K → ℂ} (hf : IsSupercuspidalCoefficient f) :
    IsSupercuspidalCoefficient (f ∘ θ) := by
  obtain ⟨V, _, _, ρ, hsm, hirr, hsc, ℓ, w, hℓ, rfl⟩ := hf
  refine ⟨V, _, _, ρ.comp θ.toMonoidHom, fun v => isSmoothVector_comp θ hθ ρ (hsm v),
    isIrreducible_comp θ ρ hirr, isSupercuspidal_comp θ hθ hθ' ρ hU hsc, ℓ, w, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hℓ
    refine ⟨⟨M.toSubgroup.comap θ.toMonoidHom, M.isOpen.preimage hθ⟩, ?_⟩
    rw [fixedVectors, Representation.mem_invariants] at hM ⊢
    rintro ⟨k, hk⟩
    have h1 := hM ⟨θ k, hk⟩
    have h2 : Representation.dual (ρ.comp θ.toMonoidHom) k = Representation.dual ρ (θ k) := by
      rw [Representation.dual_apply, Representation.dual_apply]
      simp [map_inv]
    change Representation.dual (ρ.comp θ.toMonoidHom) k ℓ = ℓ
    rw [h2]
    exact h1
  · funext g
    rfl

/-- The entrywise action of a field automorphism preserves the standard block unipotent
subgroups. -/
theorem entrywiseAut_mem_unipotentSubgroup_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (τ : E ≃ₐ[F] E) (B : BlockShape N) (x : GeneralLinear N E) :
    entrywiseAut τ N x ∈ B.unipotentSubgroup E ↔ x ∈ B.unipotentSubgroup E := by
  rw [BlockShape.mem_unipotentSubgroup_iff, BlockShape.mem_unipotentSubgroup_iff,
    BlockShape.mem_parabolic_iff, BlockShape.mem_parabolic_iff]
  simp only [entrywiseAut_apply_apply]
  have h0 : ∀ y : E, τ y = 0 ↔ y = 0 := fun y => map_eq_zero_iff τ τ.injective
  have h1 : ∀ (y : E) (c : Prop) [Decidable c], τ y = (if c then 1 else 0) ↔
      y = (if c then 1 else 0) := by
    intro y c _
    split_ifs
    · constructor
      · intro h
        exact τ.injective (h.trans (map_one τ).symm)
      · rintro rfl
        exact map_one τ
    · exact h0 y
  simp only [h0, h1]

end Langlands.BaseChange.ResidueRigidity
