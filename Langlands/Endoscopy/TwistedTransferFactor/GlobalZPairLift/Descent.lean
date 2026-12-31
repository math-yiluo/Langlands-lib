import Langlands.Endoscopy.TwistedTransferFactor.ZPairInduction
import Langlands.Stabilization.Local.WeilAbelianizationProof
import Langlands.Stabilization.Ordinary.Local.WeilLevelAbelianizationProof

/-! # Descent of auxiliary quotient cocycles to one relative Weil group -/

noncomputable section

namespace Langlands.Endoscopy.TwistedTransferFactor.InducedCentre

open Topology groupCohomology ClassFieldTheory.Global

variable {Γ C : Type} [Group Γ] [CommGroup C] [TopologicalSpace C]
  [MulDistribMulAction Γ C]

/-- Change the group along a topological isomorphism. -/
theorem hasLift_iso {W W' : Type*} [Group W] [Group W']
    [TopologicalSpace W] [TopologicalSpace W'] (e : W ≃ₜ* W') (σ : W' →* Γ)
    (h : HasLift σ C) : HasLift (σ.comp e.toMulEquiv.toMonoidHom) C := by
  let := translation σ C
  let := quotientAction σ C
  let := translation (σ.comp e.toMulEquiv.toMonoidHom) C
  let := quotientAction (σ.comp e.toMulEquiv.toMonoidHom) C
  intro f hf hz
  have hz' : IsMulCocycle₁ (f ∘ e.symm) := by
    intro x y
    simp only [Function.comp_apply, map_mul]
    rw [hz]
    change e (e.symm x) • f (e.symm y) * f (e.symm x) = _
    rw [e.apply_symm_apply]
  obtain ⟨g, d, hg, hgz, he⟩ := h (f ∘ e.symm) (hf.comp e.symm.continuous) hz'
  refine ⟨g ∘ e, d, hg.comp e.continuous, ?_, ?_⟩
  · intro x y
    rw [Function.comp_apply, map_mul]
    exact hgz (e x) (e y)
  · intro x
    simpa only [Function.comp_apply, e.symm_apply_apply] using! he (e x)

/-- A cocycle with trivial action on the kernel of `p` followed by `q`
annihilates its closed commutator subgroup. -/
theorem hasLift_quotient {W R G : Type} [Group W] [Group R] [Group G]
    [TopologicalSpace W] [IsTopologicalGroup W] [TopologicalSpace R] [T2Space C]
    (p : W →* R) (q : R →* G) (τ : G →* Γ) (hp : IsQuotientMap p)
    (hk : p.ker = (⁅(q.comp p).ker, (q.comp p).ker⁆).topologicalClosure)
    (h : HasLift (τ.comp q) C) : HasLift ((τ.comp q).comp p) C := by
  let σ := τ.comp q
  let := translation σ C
  let := quotientAction σ C
  let := translation (σ.comp p) C
  let := quotientAction (σ.comp p) C
  intro f hf hz
  let U := (q.comp p).ker
  have hu (x : U) (a : normalized C Γ) : x.val • a = a := by
    apply Subtype.ext
    funext i
    change a.val (i * τ (q (p x.val))) / (i • a.val (1 * τ (q (p x.val)))) = a.val i
    rw [show q (p x.val) = 1 from x.property, map_one, mul_one, mul_one,
      show a.val 1 = 1 from a.property, smul_one, div_one]
  let l : U →* normalized C Γ := MonoidHom.mk' (fun x : U => f x.val) (by
    intro x y
    rw [Subgroup.coe_mul, hz, hu, mul_comm])
  have hsub : (↑⁅U, U⁆ : Set W) ⊆ {x | f x = 1} := by
    rw [← U.map_subtype_commutator]
    rintro _ ⟨y, hy, rfl⟩
    exact Abelianization.commutator_subset_ker l hy
  have hker (x : W) (hx : p x = 1) : f x = 1 := by
    have hc := closure_minimal hsub (isClosed_eq hf continuous_const)
    exact hc (show x ∈ (⁅U, U⁆).topologicalClosure by rw [← hk]; exact hx)
  choose s hs using hp.surjective
  let b := f ∘ s
  have hb (x : W) : b (p x) = f x := by
    have ht := hker (x⁻¹ * s (p x)) (by rw [map_mul, hs, map_inv, inv_mul_cancel])
    have he := hz x (x⁻¹ * s (p x))
    rw [mul_inv_cancel_left, ht, smul_one, one_mul] at he
    exact he
  have hc : Continuous b := hp.continuous_iff.mpr (by rwa [show b ∘ p = f from funext hb])
  have hzb : IsMulCocycle₁ b := by
    intro x y
    obtain ⟨x, rfl⟩ := hp.surjective x
    obtain ⟨y, rfl⟩ := hp.surjective y
    rw [← map_mul, hb, hb, hb]
    exact hz x y
  obtain ⟨g, d, hg, hgz, he⟩ := h b hc hzb
  refine ⟨g ∘ p, d, hg.comp hp.continuous, ?_, fun x => (hb x).symm.trans (he (p x))⟩
  intro x y
  rw [Function.comp_apply, map_mul]
  exact hgz (p x) (p y)

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- An open kernel contains the fixing subgroup of a finite Galois layer. -/
theorem finiteLayer {F : Type} [Field F] [NumberField F]
    (τ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ* Γ) :
    ∃ (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (q : (E ≃ₐ[F] E) →* Γ),
      ∀ x, q (AlgEquiv.restrictNormalHom E x) = τ x := by
  have ho : IsOpen (τ.toMonoidHom.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    (isOpen_discrete ({1} : Set Γ)).preimage τ.continuous
  obtain ⟨L, hfin, hnormal, hL⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) _).mp
      (ho.mem_nhds τ.toMonoidHom.ker.one_mem)
  have : FiniteDimensional F L := hfin
  have : Normal F L := hnormal
  have : IsGalois F L := ⟨⟩
  let r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (L ≃ₐ[F] L) :=
    AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  have hk : r.ker ≤ τ.toMonoidHom.ker := by
    intro x hx
    apply hL
    rwa [← IntermediateField.restrictNormalHom_ker L]
  refine ⟨⟨L⟩, r.liftOfSurjective hr ⟨τ.toMonoidHom, hk⟩, fun x => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

attribute [local instance] FiniteGaloisLayer.galoisTopology

/-- The only lifting input needed on a relative Weil group is at one layer
through which the finite action factors. -/
theorem hasLift_global {F : Type} [Field F] [NumberField F]
    {c : FundamentalClass.ClassFamily.{0}} {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F (AlgebraicClosure F) h) [T2Space C]
    (τ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ* Γ)
    (hl : ∀ (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (q : (E ≃ₐ[F] E) →* Γ),
      HasLift (q.comp (RelativeWeilGroup.projection c F E)) C) :
    HasLift (τ.toMonoidHom.comp S.toGalois.toMonoidHom) C := by
  obtain ⟨E, q, hq⟩ := finiteLayer τ
  have hs := Stabilization.Local.WeilAbelianization.level_surjective S
  obtain ⟨ho, hk⟩ := Stabilization.Ordinary.Local.weilLevelAbelianization c F _ h S hs E
  have he : τ.toMonoidHom.comp S.toGalois.toMonoidHom =
      (q.comp (RelativeWeilGroup.projection c F E)).comp (S.toLevel E).toMonoidHom := by
    ext x
    change τ (S.toGalois x) = q (RelativeWeilGroup.projection c F E (S.toLevel E x))
    rw [← S.restrictNormalHom_toGalois E, hq]
  rw [he]
  exact hasLift_quotient (S.toLevel E).toMonoidHom (RelativeWeilGroup.projection c F E) q
    (ho.isQuotientMap (S.toLevel E).continuous (hs E)) hk (hl E q)

end Langlands.Endoscopy.TwistedTransferFactor.InducedCentre
