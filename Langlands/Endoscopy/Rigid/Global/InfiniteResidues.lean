import Langlands.Endoscopy.Rigid.Global.DivisorResidues
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison

/-! # The conditions at infinity on the quotient of the cocharacter lattices -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GaloisCohomology CocharacterData

universe u t

variable {Y : Type t} [AddCommGroup Y]

namespace CocharacterData

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] (C : CocharacterData Γ Y)

/-- The action of a group element on the coefficient quotient. -/
def residueAction (σ : Γ) : (Y ⧸ C.inner) →ₗ[ℤ] (Y ⧸ C.inner) :=
  C.inner.mapQ C.inner (C.act σ) (C.stable σ)

@[simp] theorem residueAction_mk (σ : Γ) (y : Y) :
    C.residueAction σ (C.inner.mkQ y) = C.inner.mkQ (C.act σ y) := rfl

/-- A linear endomorphism invariant under the stabilizer kills representatives
of local torsion classes in a torsion-free lattice. -/
theorem invariant_zero [Module.IsTorsionFree ℤ Y] (a : X) (N : Y →ₗ[ℤ] Y)
    (h : ∀ σ : Γ, σ • a = a → ∀ y, N (C.act σ y) = N y) (y : Y)
    (hy : (C.augmentationAt a).mkQ y ∈ Submodule.torsion ℤ (C.LocalPlus a)) : N y = 0 := by
  have hker : C.augmentationAt a ≤ LinearMap.ker N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, z, hσ, _, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, h σ hσ, sub_self])
  obtain ⟨m, hm⟩ := (Submodule.mem_torsion_iff _).mp hy
  rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
  have hn := LinearMap.mem_ker.mp (hker hm)
  rw [map_smul] at hn
  exact smul_right_injective Y (nonZeroDivisors.coe_ne_zero m) (hn.trans (smul_zero _).symm)

end CocharacterData

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (C : CocharacterData Gal(AlgebraicClosure F/F) Y)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "P₀" => absoluteSystem ιF

/-- The image in the global Galois group of conjugation at a real completion. -/
def realConjugation (v : InfinitePlace F) (hr : v.IsReal) : Γ :=
  decomp ιF (.inl v) (closureConj v hr)

theorem realConjugation_sq (v : InfinitePlace F) (hr : v.IsReal) :
    realConjugation ιF v hr * realConjugation ιF v hr = 1 := by
  have he : (closureConj v hr)⁻¹ = closureConj v hr :=
    (eq_one_or_eq_closureConj v hr _).resolve_left (inv_ne_one.mpr (closureConj_ne_one v hr))
  unfold realConjugation
  have hsq : closureConj v hr * closureConj v hr = 1 := by
    simpa only [he] using inv_mul_cancel (closureConj v hr)
  let d := decomp ιF (.inl v)
  exact (map_mul d (closureConj v hr) (closureConj v hr)).symm.trans
    ((congrArg d hsq).trans (map_one d))

/-- The degree-zero residue families with the real norm and complex vanishing conditions. -/
def allowedResidues : Submodule ℤ (Place F →₀ (Y ⧸ C.inner)) where
  carrier := {f | degree f = 0 ∧ ∀ v : InfinitePlace F,
    (v.IsComplex → f (.inl v) = 0) ∧ ∀ hr : v.IsReal,
      f (.inl v) + C.residueAction (realConjugation ιF v hr) (f (.inl v)) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hfv⟩ ⟨hg, hgv⟩
    refine ⟨by rw [map_add, hf, hg, add_zero], fun v => ⟨fun hc => ?_, fun hr => ?_⟩⟩
    · rw [Finsupp.add_apply, (hfv v).1 hc, (hgv v).1 hc, add_zero]
    · rw [Finsupp.add_apply, map_add, add_add_add_comm, (hfv v).2 hr, (hgv v).2 hr, add_zero]
  smul_mem' := by
    rintro n f ⟨hf, hfv⟩
    refine ⟨by rw [map_smul, hf, smul_zero], fun v => ⟨fun hc => ?_, fun hr => ?_⟩⟩
    · rw [Finsupp.smul_apply, (hfv v).1 hc, smul_zero]
    · rw [Finsupp.smul_apply, map_smul, ← smul_add, (hfv v).2 hr, smul_zero]

variable [Module.IsTorsionFree ℤ Y]

theorem reduceLocal_complex (v : InfinitePlace F) (hc : v.IsComplex)
    (x : C.LocalTor ((P₀).dot (.inl v))) : C.reduceLocal _ x.val = 0 := by
  obtain ⟨y, hy⟩ := (C.augmentationAt ((P₀).dot (.inl v))).mkQ_surjective x.val
  have ht := x.property
  rw [← hy] at ht ⊢
  have hz : y = 0 := C.invariant_zero _ LinearMap.id (by
    intro σ hs z
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ιF _ _).mp hs
    have he : τ = 1 := eq_one_of_isComplex v hc τ
    rw [he, map_one, map_one]; rfl) y ht
  rw [hz, map_zero, map_zero]

theorem reduceLocal_real (v : InfinitePlace F) (hr : v.IsReal)
    (x : C.LocalTor ((P₀).dot (.inl v))) : C.reduceLocal _ x.val +
      C.residueAction (realConjugation ιF v hr) (C.reduceLocal _ x.val) = 0 := by
  obtain ⟨y, hy⟩ := (C.augmentationAt ((P₀).dot (.inl v))).mkQ_surjective x.val
  have ht := x.property
  rw [← hy] at ht ⊢
  have hz : y + C.act (realConjugation ιF v hr) y = 0 :=
    C.invariant_zero _ (LinearMap.id + C.act (realConjugation ιF v hr)) (by
      intro σ hs z
      obtain ⟨τ, he⟩ := (absoluteSystem_stabilizer ιF _ _).mp hs
      rcases eq_one_or_eq_closureConj v hr τ with h | h
      · have hτ : τ = 1 := h
        rw [← he, hτ, map_one, map_one]; rfl
      · have hσ : σ = realConjugation ιF v hr := he.symm.trans (congrArg (decomp ιF (.inl v)) h)
        rw [hσ, LinearMap.add_apply, LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.id_apply, ← Module.End.mul_apply, ← map_mul, realConjugation_sq, map_one]
        exact add_comm _ _) y ht
  rw [C.reduceLocal_mk, C.residueAction_mk, ← map_add, hz, map_zero]

/-- Reduction at all chosen lifts with the archimedean conditions included. -/
def globalResidues : GlobalPlusTor ιF C →ₗ[ℤ] allowedResidues ιF C :=
  ((P₀).residues C).codRestrict _ fun x => ⟨(P₀).degree_residues C x, fun v =>
    ⟨fun hc => reduceLocal_complex ιF C v hc ((P₀).localizations C x (.inl v)),
     fun hr => reduceLocal_real ιF C v hr ((P₀).localizations C x (.inl v))⟩⟩

end Langlands.Endoscopy.Rigid.Global
