import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi
import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Endoscopy.Classical.UnitaryLevi
import Langlands.Representation.RealReductive.TensorFactorization
import Langlands.Endoscopy.Real.AngularPrincipalSeries

/-!
# Archimedean classical Levi subgroups as products, and Hilbert block models

The standard Levi subgroups of the archimedean symplectic and odd orthogonal groups over `ℝ`
and `ℂ` (`bcLeviEquiv`) and of the quasi-split real unitary groups (`unitaryLeviEquiv`) are
isomorphic, as topological groups, to products `∏ k, GL_{width k}(E) × G₀` of general linear
blocks and a residual group of the same type.

A Hilbert block model (`IsHilbertBlockModel`) of a representation `π` of such a product
realizes `π` as the completed tensor product of representations `τ k` of the blocks and `σ`
of the residual factor, indexed by `Option ι` (`LeviFactor`). Every irreducible unitary `π`
has one, with irreducible unitary factors (`exists_isHilbertBlockModel` and the archimedean
cases `bcReal_exists_isHilbertBlockModel`, `bcComplex_exists_isHilbertBlockModel`,
`unitary_exists_isHilbertBlockModel`), and the factors are unique up to equivalence
(`IsHilbertBlockModel.isEquivalent`). This is the decomposition
`π = τ₁ ⊠ ⋯ ⊠ τ_m ⊠ π₀` of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §2.5.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual SplitBC

/-- A subgroup equality as an isomorphism of topological groups. -/
def subgroupCongrHom {G : Type*} [Group G] [TopologicalSpace G] {H H' : Subgroup G}
    (h : H = H') : H ≃ₜ* H' where
  toFun g := ⟨g.1, h ▸ g.2⟩
  invFun g := ⟨g.1, h ▸ g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

section Factors

universe u x uM w v

variable {ι : Type x} (A : ι → Type u) (H : Type u)

/-- The factors of a product `(∏ k, A k) × H`, indexed by `Option ι`: `none` is the
residual factor `H` and `some k` the block `A k`. -/
def LeviFactor : Option ι → Type u
  | none => H
  | some k => A k

namespace LeviFactor

instance instGroup [∀ k, Group (A k)] [Group H] : ∀ o, Group (LeviFactor A H o)
  | none => inferInstanceAs (Group H)
  | some k => inferInstanceAs (Group (A k))

instance instTopologicalSpace [∀ k, TopologicalSpace (A k)] [TopologicalSpace H] :
    ∀ o, TopologicalSpace (LeviFactor A H o)
  | none => inferInstanceAs (TopologicalSpace H)
  | some k => inferInstanceAs (TopologicalSpace (A k))

variable [∀ k, Group (A k)] [Group H] [∀ k, TopologicalSpace (A k)] [TopologicalSpace H]

instance instIsTopologicalGroup [∀ k, IsTopologicalGroup (A k)] [IsTopologicalGroup H] :
    ∀ o, IsTopologicalGroup (LeviFactor A H o)
  | none => inferInstanceAs (IsTopologicalGroup H)
  | some k => inferInstanceAs (IsTopologicalGroup (A k))

/-- The `Option`-indexed product is the product of the blocks and the residual factor. -/
def optionEquiv : (∀ o, LeviFactor A H o) ≃ₜ* (∀ k, A k) × H where
  toFun g := (fun k => g (some k), g none)
  invFun p := fun o => Option.rec (motive := fun o => LeviFactor A H o) p.2 p.1 o
  left_inv g := by
    funext o
    cases o <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun k => continuous_apply (some k)).prodMk (continuous_apply none)
  continuous_invFun := by
    refine continuous_pi fun o => ?_
    cases o with
    | none => exact continuous_snd
    | some k => exact (continuous_apply k).comp continuous_fst

@[simp] theorem optionEquiv_apply (g : ∀ o, LeviFactor A H o) :
    optionEquiv A H g = (fun k => g (some k), g none) := rfl

/-- The family of representations of the factors with residual representation `σ` and block
representations `τ`. -/
def rep (τ : ∀ k, HilbertRepresentation.{u, v} (A k)) (σ : HilbertRepresentation.{u, v} H) :
    ∀ o, HilbertRepresentation.{u, v} (LeviFactor A H o)
  | none => σ
  | some k => τ k

end LeviFactor

open HilbertRepresentation

variable [∀ k, Group (A k)] [Group H] [∀ k, TopologicalSpace (A k)] [TopologicalSpace H]
  {M : Type uM} [Group M] [TopologicalSpace M]

/-- The pullback of a representation of `M` along an identification `(∏ k, A k) × H ≅ M`
to the `Option`-indexed product of the factors. -/
def leviPullback (e : ((∀ k, A k) × H) ≃ₜ* M) (π : HilbertRepresentation.{uM, w} M) :
    HilbertRepresentation.{max u x, w} (∀ o, LeviFactor A H o) :=
  π.restrictHom ((e.toMulEquiv.toMonoidHom).comp (LeviFactor.optionEquiv A H).toMulEquiv.toMonoidHom)
    (e.continuous.comp (LeviFactor.optionEquiv A H).continuous)

/-- **Hilbert block model.** Along the identification `e : (∏ k, A k) × H ≅ M`, the
representation `π` of `M` is the completed tensor product of the representations `τ k` of
the blocks and `σ` of the residual factor. -/
def IsHilbertBlockModel [Fintype ι] (e : ((∀ k, A k) × H) ≃ₜ* M)
    (π : HilbertRepresentation.{uM, w} M) (τ : ∀ k, HilbertRepresentation.{u, v} (A k))
    (σ : HilbertRepresentation.{u, v} H) : Prop :=
  IsTensorProduct (leviPullback A H e π) (LeviFactor.rep A H τ σ)

theorem isUnitary_leviPullback (e : ((∀ k, A k) × H) ≃ₜ* M)
    {π : HilbertRepresentation.{uM, w} M} (hπ : π.IsUnitary) :
    (leviPullback A H e π).IsUnitary := fun _ x y => hπ _ x y

theorem isIrreducible_leviPullback (e : ((∀ k, A k) × H) ≃ₜ* M)
    {π : HilbertRepresentation.{uM, w} M} (hπ : π.IsIrreducible) :
    (leviPullback A H e π).IsIrreducible := by
  refine ⟨hπ.1, fun W hW hinv => hπ.2 W hW fun m x hx => ?_⟩
  obtain ⟨g, rfl⟩ := ((LeviFactor.optionEquiv A H).trans e).surjective m
  exact hinv g x hx

/-- **Existence of Hilbert block models.** If the blocks and the residual factor have the
property that primary unitary representations contain irreducible subrepresentations, then
every irreducible unitary representation of `M ≅ (∏ k, A k) × H` is the completed tensor
product of irreducible unitary representations of the blocks and of the residual factor. -/
theorem exists_isHilbertBlockModel [Fintype ι] [DecidableEq ι] [∀ k, IsTopologicalGroup (A k)]
    [IsTopologicalGroup H]
    (hA : ∀ k, Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{w} (A k))
    (hH : Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{w} H)
    (e : ((∀ k, A k) × H) ≃ₜ* M) (π : HilbertRepresentation.{uM, w} M) (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) :
    ∃ (τ : ∀ k, HilbertRepresentation.{u, w} (A k)) (σ : HilbertRepresentation.{u, w} H),
      (∀ k, (τ k).IsUnitary ∧ (τ k).IsIrreducible) ∧ σ.IsUnitary ∧ σ.IsIrreducible ∧
        IsHilbertBlockModel A H e π τ σ := by
  have hI : ∀ o, Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{w}
      (LeviFactor A H o) := by
    intro o
    cases o with
    | none => exact hH
    | some k => exact hA k
  obtain ⟨ρ, hu, hi, ht⟩ := exists_isTensorProduct hI (leviPullback A H e π)
    (isUnitary_leviPullback A H e hπu) (isIrreducible_leviPullback A H e hπi)
  refine ⟨fun k => ρ (some k), ρ none, fun k => ⟨hu (some k), hi (some k)⟩, hu none, hi none, ?_⟩
  have hρ : LeviFactor.rep A H (fun k => ρ (some k)) (ρ none) = ρ := by
    funext o
    cases o <;> rfl
  exact (congrArg (fun r => IsTensorProduct (leviPullback A H e π) r) hρ).mpr ht

/-- **Uniqueness of Hilbert block models.** Two Hilbert block models of an irreducible
unitary representation by unitary factors have equivalent blocks and equivalent residual
factors. -/
theorem IsHilbertBlockModel.isEquivalent [Fintype ι] [DecidableEq ι]
    {e : ((∀ k, A k) × H) ≃ₜ* M} {π : HilbertRepresentation.{uM, w} M} (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) {τ : ∀ k, HilbertRepresentation.{u, v} (A k)}
    {σ : HilbertRepresentation.{u, v} H} {τ' : ∀ k, HilbertRepresentation.{u, v} (A k)}
    {σ' : HilbertRepresentation.{u, v} H} (h : IsHilbertBlockModel A H e π τ σ)
    (h' : IsHilbertBlockModel A H e π τ' σ') (hτ : ∀ k, (τ k).IsUnitary) (hσ : σ.IsUnitary)
    (hτ' : ∀ k, (τ' k).IsUnitary) (hσ' : σ'.IsUnitary) :
    (∀ k, (τ k).IsEquivalent (τ' k)) ∧ σ.IsEquivalent σ' := by
  obtain ⟨R⟩ := h
  obtain ⟨R'⟩ := h'
  have hu : ∀ o, (LeviFactor.rep A H τ σ o).IsUnitary := by
    intro o
    cases o with
    | none => exact hσ
    | some k => exact hτ k
  have hu' : ∀ o, (LeviFactor.rep A H τ' σ' o).IsUnitary := by
    intro o
    cases o with
    | none => exact hσ'
    | some k => exact hτ' k
  have hpu := isUnitary_leviPullback A H e hπu
  have hpi := isIrreducible_leviPullback A H e hπi
  exact ⟨fun k => TensorRealization.isEquivalent_factor R R' hpu hpi hu hu' (some k),
    TensorRealization.isEquivalent_factor R R' hpu hpi hu hu' none⟩

end Factors

section BC

variable (b : Family) (n : ℕ) (K : Type*) [RCLike K] [IsModuleTopology ℝ (Mat b n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b n K)).IsPositive)
  (c : EvenOrthogonal.Cuts n)

theorem bcStandard_leviSubgroup :
    (bcStandard b n K hp c).pair.leviSubgroup = LeviBlocks.leviM b c K := by
  ext g
  rw [(bcStandard b n K hp c).mem_levi_iff_shape (bc_scalar K b n hp _ _)
    (cutLabel_monotone c)]
  rfl

/-- The standard archimedean Levi subgroup of `Sp_{2n}` or `SO_{2n+1}` over `ℝ` or `ℂ` is
`∏_k GL_{width k} × G_{n - c.last}`. -/
def bcLeviEquiv :
    (c.Blocks K × points b (n - c.last) K) ≃ₜ* (bcStandard b n K hp c).pair.leviSubgroup :=
  (LeviBlocks.leviEquiv c).trans (subgroupCongrHom (bcStandard_leviSubgroup b n K hp c).symm)

end BC

section BCModels

universe w

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- Every irreducible unitary representation of a standard Levi subgroup of real `Sp_{2n}` or
`SO_{2n+1}` is the completed tensor product of irreducible unitary representations of the
blocks `GL_{width k}(ℝ)` and of the residual group. -/
theorem bcReal_exists_isHilbertBlockModel
    (π : HilbertRepresentation.{0, w}
      (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible) :
    ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin (c.width k)) ℝ))
      (σ : HilbertRepresentation.{0, w} (points b (n - c.last) ℝ)),
      (∀ k, (τ k).IsUnitary ∧ (τ k).IsIrreducible) ∧ σ.IsUnitary ∧ σ.IsIrreducible ∧
        IsHilbertBlockModel _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) π τ σ :=
  exists_isHilbertBlockModel _ _
    (fun k => (glReal (c.width k)).primaryRepresentationsHaveIrreducibleSubspace)
    (bcReal b (n - c.last)).primaryRepresentationsHaveIrreducibleSubspace _ π hπu hπi

/-- Every irreducible unitary representation of a standard Levi subgroup of complex `Sp_{2n}`
or `SO_{2n+1}` is the completed tensor product of irreducible unitary representations of the
blocks `GL_{width k}(ℂ)` and of the residual group. -/
theorem bcComplex_exists_isHilbertBlockModel
    (π : HilbertRepresentation.{0, w}
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible) :
    ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w} (points b (n - c.last) ℂ)),
      (∀ k, (τ k).IsUnitary ∧ (τ k).IsIrreducible) ∧ σ.IsUnitary ∧ σ.IsIrreducible ∧
        IsHilbertBlockModel _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) π τ σ :=
  exists_isHilbertBlockModel _ _
    (fun k => (glComplex (c.width k)).primaryRepresentationsHaveIrreducibleSubspace)
    (bcComplex b (n - c.last)).primaryRepresentationsHaveIrreducibleSubspace _ π hπu hπi

end BCModels

section Unitary

universe w

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

theorem unitaryStandard_leviSubgroup :
    (unitaryStandard b c).pair.leviSubgroup =
      QuasiSplitUnitary.Levi.subgroup Complex.conjAe b c := by
  ext g
  rw [(unitaryStandard b c).mem_levi_iff_shape (unitary_scalar _ _) (cutLabel_monotone c)]
  rfl

/-- The standard archimedean Levi subgroup of the quasi-split unitary group is
`∏_k GL_{width k}(ℂ) × U_{size b (n - c.last)}`. -/
def unitaryLeviEquiv :
    (c.Blocks ℂ × QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last))) ≃ₜ*
      (unitaryStandard b c).pair.leviSubgroup :=
  (QuasiSplitUnitary.Levi.continuousProductEquiv Complex.conjAe Langlands.Endoscopy.Real.conjAe_mul_self b c
    Complex.continuous_conj).trans (subgroupCongrHom (unitaryStandard_leviSubgroup b c).symm)

/-- Every irreducible unitary representation of a standard Levi subgroup of the quasi-split
real unitary group is the completed tensor product of irreducible unitary representations of
the blocks `GL_{width k}(ℂ)` and of the residual unitary group. -/
theorem unitary_exists_isHilbertBlockModel
    (π : HilbertRepresentation.{0, w} (unitaryStandard b c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible) :
    ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w}
        (QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))),
      (∀ k, (τ k).IsUnitary ∧ (τ k).IsIrreducible) ∧ σ.IsUnitary ∧ σ.IsIrreducible ∧
        IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ :=
  exists_isHilbertBlockModel _ _
    (fun k => (glComplex (c.width k)).primaryRepresentationsHaveIrreducibleSubspace)
    (unitaryReal (size b (n - c.last))).primaryRepresentationsHaveIrreducibleSubspace _ π hπu hπi

end Unitary

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
