import Langlands.Representation.RealReductive.ParabolicRootTrace
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition

/-!
# The half-sum of an adapted positive system on the split component

Let `P = MAN` be a parabolic pair whose split component `𝔞 = P.splitPart` is `𝔥 ∩ 𝔭` for a
θ-stable Cartan subalgebra `𝔥`, and let `Φ` be a positive system of the roots of `(𝔤_ℂ, 𝔥_ℂ)`
adapted to `P` (every nonimaginary root in `Φ` has positive real part at the regular element
`H₀` of `𝔞`). Then for `Y ∈ 𝔞`

`∑_{β ∈ Φ} β(Y) = 2 ρ_P(Y)`, equivalently `ρ_Φ(Y) = ρ_P(Y)`

(`sum_cartanRoot_splitToCartan`, `rhoFunctional_splitToCartan`), where `ρ_P` is the half-sum
of the positive restricted roots with multiplicities.

The proof computes the trace of `ad Y` on the complexified nilradical `𝔫_ℂ` in two ways. On
one side it is the trace of `ad Y` on `𝔫`, which is `2 ρ_P(Y)` (`trace_nilradicalAd`). On the
other side `𝔫_ℂ` is the sum of the root spaces `𝔤_β` of the nonimaginary roots `β ∈ Φ`
(`range_baseChange_eq_biSup`), each of dimension one with `ad Y` acting by `β(Y)`; the
imaginary roots vanish on `𝔞`. For the inclusion `𝔤_β ⊆ 𝔫_ℂ` the real and imaginary parts of
a root vector are restricted root vectors for the real form `Re β|_𝔞`; for `𝔫 ⊆ ⊕ 𝔤_β` a
restricted root vector, an eigenvector of `ad H₁` for a generic `H₁ ∈ 𝔞`, lies in the sum of
the eigenspaces of `ad H₁` for its eigenvalue (`mem_biSup_of_mem_eigenspace`).

This is the compatibility of `ρ` with an ordering of the roots of `(𝔤, 𝔥)` adapted to `𝔞`
used in Wallach 1988, 7.4.8, printed p. 248.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- **Grouping by eigenvalues.** If a module is the sum of submodules `W i`, each inside the
eigenspace of `D` for `ev i`, then an eigenvector of `D` for `c` lies in the sum of the `W i`
with `ev i = c`. -/
theorem mem_biSup_of_mem_eigenspace {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    (D : Module.End K M) (W : ι → Submodule K M) (ev : ι → K)
    (hW : ∀ i, W i ≤ D.eigenspace (ev i)) (htop : ⊤ ≤ ⨆ i, W i) {c : K} {v : M}
    (hv : v ∈ D.eigenspace c) : v ∈ ⨆ (i) (_ : ev i = c), W i := by
  have hv' : v ∈ ⨆ i, W i := htop Submodule.mem_top
  rw [iSup_split W (fun i => ev i = c)] at hv'
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv'
  have hle : (⨆ (i) (_ : ev i = c), W i) ≤ D.eigenspace c :=
    iSup₂_le fun i hi => hi ▸ hW i
  have ha' : a ∈ D.eigenspace c := hle ha
  have hb' : b ∈ D.eigenspace c := by
    have h := sub_mem hv ha'
    rwa [add_sub_cancel_left] at h
  have hle' : (⨆ (i) (_ : ¬ ev i = c), W i) ≤ ⨆ (μ) (_ : μ ≠ c), D.eigenspace μ :=
    iSup₂_le fun i hi => (hW i).trans (le_iSup₂_of_le (ev i) hi le_rfl)
  have hb'' : b ∈ ⨆ (μ) (_ : μ ≠ c), D.eigenspace μ := hle' hb
  have h0 : b = 0 :=
    Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep D c) b hb' hb''
  rw [h0, add_zero]
  exact ha

namespace ParabolicPair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- A restricted root space of a form positive at the regular element lies in the
nilradical. -/
theorem rootSpace_le_nilradical_of_pos {α : Module.Dual ℝ P.splitPart}
    (hα : 0 < α P.regularElement) : P.rootSpace α ≤ P.nilradical := by
  by_cases h : P.rootSpace α = ⊥
  · rw [h]
    exact bot_le
  · refine P.rootSpace_le_nilradical ⟨⟨fun h0 => ?_, h⟩, hα⟩
    rw [h0, LinearMap.zero_apply] at hα
    exact lt_irrefl _ hα

section Split

variable (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include hSplit in
/-- A vector of `𝔞` lies in `𝔥 ∩ 𝔭`. -/
theorem mem_cartan_pSpace_of_mem {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ P.splitPart) :
    X ∈ 𝔥 ∧ X ∈ R.pSpace := by
  rw [hSplit] at hX
  obtain ⟨X', hX', he⟩ := Submodule.mem_map.mp hX
  have h : X' = X := Subtype.ext he
  exact h ▸ hX'

include hSplit in
theorem inclusion_mem_cartan_pSpace (Y : P.splitPart) :
    (Submodule.inclusion P.splitPart_le Y : R.lieAlgebra) ∈ 𝔥 ∧
      (Submodule.inclusion P.splitPart_le Y : R.lieAlgebra) ∈ R.pSpace :=
  mem_cartan_pSpace_of_mem hSplit Y.2

/-- The split component `𝔞 = 𝔥 ∩ 𝔭` as a subspace of `𝔥`. -/
def splitToCartan : P.splitPart →ₗ[ℝ] 𝔥 :=
  LinearMap.codRestrict 𝔥.toSubmodule
    (Submodule.inclusion P.splitPart_le : P.splitPart →ₗ[ℝ] R.lieAlgebra)
    (fun Y => (inclusion_mem_cartan_pSpace hSplit Y).1)

@[simp]
theorem coe_splitToCartan (Y : P.splitPart) :
    (((P.splitToCartan hSplit Y : 𝔥) : R.lieAlgebra) : 𝔸) = (Y : 𝔸) :=
  rfl

/-- The real form `Re β|_𝔞` on the split component. -/
def restrictedRoot (β : 𝔥 →ₗ[ℝ] ℂ) : Module.Dual ℝ P.splitPart :=
  Complex.reLm ∘ₗ β ∘ₗ P.splitToCartan hSplit

theorem restrictedRoot_apply (β : 𝔥 →ₗ[ℝ] ℂ) (Y : P.splitPart) :
    P.restrictedRoot hSplit β Y = (β (P.splitToCartan hSplit Y)).re :=
  rfl

include hSplit in
/-- Roots take real values on the split component. -/
theorem cartanRoot_splitToCartan (h𝔥 : R.IsThetaStableCartan 𝔥) {β : 𝔥 →ₗ[ℝ] ℂ}
    (hβ : R.IsCartanRoot 𝔥 β) (Y : P.splitPart) :
    β (P.splitToCartan hSplit Y) = (P.restrictedRoot hSplit β Y : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact RealReductiveGroup.cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hβ _
      (inclusion_mem_cartan_pSpace hSplit Y).2

/-- The real and imaginary parts of a root vector are restricted root vectors. -/
theorem lie_parts_of_mem_cartanRootSpace (h𝔥 : R.IsThetaStableCartan 𝔥) {β : 𝔥 →ₗ[ℝ] ℂ}
    (hβ : R.IsCartanRoot 𝔥 β) {A B : R.lieAlgebra}
    (hX : (1 : ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B ∈ R.cartanRootSpace 𝔥 β) (H : P.splitPart) :
    ⁅((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra), A⁆ = P.restrictedRoot hSplit β H • A ∧
      ⁅((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra), B⁆ =
        P.restrictedRoot hSplit β H • B := by
  have he := (RealReductiveGroup.mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hX
    (P.splitToCartan hSplit H)
  let Yc : R.complexLieAlgebra :=
    (1 : ℂ) ⊗ₜ[ℝ] ((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra)
  rw [cartanRoot_splitToCartan hSplit h𝔥 hβ, lie_add Yc, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul, smul_add,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul] at he
  constructor
  · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
  · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he

theorem mem_rootSpace_of_lie {α : Module.Dual ℝ P.splitPart} {A : R.lieAlgebra}
    (hA : ∀ H : P.splitPart,
      ⁅((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra), A⁆ = α H • A) :
    (A : 𝔸) ∈ P.rootSpace α := by
  refine P.mem_rootSpace.2 ⟨A.2, fun H => ?_⟩
  have h := congrArg Subtype.val (hA H)
  simpa [LieSubalgebra.coe_bracket, Ring.lie_def] using h

/-- The nilradical as a subspace of `𝔤`. -/
abbrev lieNilradical : Submodule ℝ R.lieAlgebra :=
  P.nilradical.comap R.lieAlgebra.incl.toLinearMap

theorem lie_mem_lieNilradical (H : P.splitPart) {X : R.lieAlgebra} (hX : X ∈ P.lieNilradical) :
    ⁅((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra), X⁆ ∈ P.lieNilradical := by
  show ((⁅((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra), X⁆ : R.lieAlgebra) : 𝔸) ∈
    P.nilradical
  have h := P.splitBracket_mem_nilradical H hX
  rw [splitBracket_apply] at h
  simpa [LieSubalgebra.coe_bracket, Ring.lie_def] using h

/-- `ad H` on the nilradical as a subspace of `𝔤`. -/
def lieNilradicalAd (H : P.splitPart) : Module.End ℝ P.lieNilradical :=
  (LieAlgebra.ad ℝ R.lieAlgebra ((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra)).restrict
    fun _ hX => lie_mem_lieNilradical hSplit H hX

theorem nilradical_le_lieAlgebra : P.nilradical ≤ R.lieAlgebra.toSubmodule :=
  iSup₂_le fun _ _ _ h => (P.mem_rootSpace.mp h).1

/-- The nilradical as a subspace of `𝔤` and of `𝔸`. -/
def lieNilradicalEquiv : P.lieNilradical ≃ₗ[ℝ] P.nilradical where
  toFun X := ⟨X.val, X.prop⟩
  invFun X := ⟨⟨X, nilradical_le_lieAlgebra X.prop⟩, X.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictedRoot_neg (β : 𝔥 →ₗ[ℝ] ℂ) :
    P.restrictedRoot hSplit (-β) = -P.restrictedRoot hSplit β := by
  ext Y
  simp [restrictedRoot_apply]

theorem lie_of_mem_rootSpace {α : Module.Dual ℝ P.splitPart} {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.rootSpace α) (H : P.splitPart) :
    ⁅((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra), X⁆ = α H • X := by
  apply Subtype.ext
  have h := (P.mem_rootSpace.1 hX).2 H
  simpa [LieSubalgebra.coe_bracket, Ring.lie_def] using h

/-- `ad(1 ⊗ H)` on `1 ⊗ X` for a restricted root vector `X`. -/
theorem one_tmul_mem_eigenspace {α : Module.Dual ℝ P.splitPart} {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.rootSpace α) (H : P.splitPart) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ (LieAlgebra.ad ℂ R.complexLieAlgebra
      ((1 : ℂ) ⊗ₜ[ℝ] ((P.splitToCartan hSplit H : 𝔥) : R.lieAlgebra))).eigenspace
        (α H : ℂ) := by
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    one_mul, lie_of_mem_rootSpace hSplit hX H, TensorProduct.tmul_smul, Complex.coe_smul]
  rfl

/-- Finitely many nonzero functionals on a real vector space have a common nonzero point. -/
theorem exists_forall_mem_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset (Module.Dual ℝ V)) : ∃ x : V, ∀ f ∈ S, f ≠ 0 → f x ≠ 0 := by
  have : Finite {f // f ∈ S ∧ f ≠ 0} :=
    Finite.of_injective (fun f => (⟨f.1, f.2.1⟩ : S)) fun a b h =>
      Subtype.ext (congrArg Subtype.val h :)
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (ι := {f // f ∈ S ∧ f ≠ 0}) (fun f => f.1) fun f => by
      by_contra! h
      exact f.2.2 (LinearMap.ext h)
  exact ⟨x, fun f hf hf0 => hx ⟨f, hf, hf0⟩⟩

section Adapted

variable (h𝔥 : R.IsThetaStableCartan 𝔥) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
  (hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
    ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re)

include hadapt in
theorem restrictedRoot_pos {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : β ∈ Φ) (hβi : ¬ R.IsImaginaryCartanRoot 𝔥 β) :
    0 < P.restrictedRoot hSplit β P.regularElement :=
  hadapt β hβ hβi _ (coe_splitToCartan hSplit _)

include hSplit hadapt in
/-- The root spaces of the nonimaginary roots in `Φ` lie in `𝔫_ℂ`. -/
theorem cartanRootSpace_le_range (h𝔥 : R.IsThetaStableCartan 𝔥) {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : β ∈ Φ)
    (hβr : R.IsCartanRoot 𝔥 β) (hβi : ¬ R.IsImaginaryCartanRoot 𝔥 β) :
    R.cartanRootSpace 𝔥 β ≤ LinearMap.range ((P.lieNilradical.subtype).baseChange ℂ) := by
  intro x hx
  obtain ⟨A, B, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul x
  have hparts := lie_parts_of_mem_cartanRootSpace hSplit h𝔥 hβr hx
  have hpos := restrictedRoot_pos hSplit hadapt hβ hβi
  have hA : A ∈ P.lieNilradical := rootSpace_le_nilradical_of_pos hpos
    (mem_rootSpace_of_lie hSplit fun H => (hparts H).1)
  have hB : B ∈ P.lieNilradical := rootSpace_le_nilradical_of_pos hpos
    (mem_rootSpace_of_lie hSplit fun H => (hparts H).2)
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨A, hA⟩ : P.lieNilradical) + Complex.I ⊗ₜ[ℝ] (⟨B, hB⟩ : P.lieNilradical),
    ?_⟩
  simp [LinearMap.baseChange_tmul]

open Classical in
include hSplit hadapt in
/-- For a positive restricted root `α` and `X ∈ 𝔤_α`, `1 ⊗ X` lies in the sum of the root
spaces of the nonimaginary roots in `Φ`: it is an eigenvector of `ad(1 ⊗ H₁)` for a generic
`H₁ ∈ 𝔞`, whose eigenvalue `α(H₁)` is taken on `𝔤_β` only for the roots `β` restricting to
`α`. -/
theorem one_tmul_mem_biSup (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.rootSpace α) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ ⨆ β ∈ Φ.filter (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β),
      R.cartanRootSpace 𝔥 β := by
  obtain ⟨H₁, hH₁⟩ := exists_forall_mem_apply_ne_zero
    (insert α (Φ.image (fun β => P.restrictedRoot hSplit β - α) ∪
      Φ.image (fun β => -P.restrictedRoot hSplit β - α)))
  have hα0 : α H₁ ≠ 0 := hH₁ α (Finset.mem_insert_self _ _) hα.1.1
  have hgen : ∀ β : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 β →
      P.restrictedRoot hSplit β H₁ = α H₁ → P.restrictedRoot hSplit β = α := by
    intro β hβ he
    by_contra hne
    have hne' : P.restrictedRoot hSplit β - α ≠ 0 := sub_ne_zero.mpr hne
    have h0 : (P.restrictedRoot hSplit β - α) H₁ = 0 := by
      rw [LinearMap.sub_apply, he, sub_self]
    rcases (hΦ.1 β).1 hβ with hβΦ | hβΦ
    · exact hH₁ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨β, hβΦ, rfl⟩))) hne' h0
    · exact hH₁ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨-β, hβΦ, by simp only [restrictedRoot_neg, neg_neg]⟩))) hne' h0
  let ι := {β : 𝔥 →ₗ[ℝ] ℂ // R.IsCartanRoot 𝔥 β}
  let W : Option ι → Submodule ℂ R.complexLieAlgebra := fun o => o.elim
    (LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ)) fun β => R.cartanRootSpace 𝔥 β.1
  let ev : Option ι → ℂ := fun o => o.elim 0 fun β => β.1 (P.splitToCartan hSplit H₁)
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra
    ((1 : ℂ) ⊗ₜ[ℝ] ((P.splitToCartan hSplit H₁ : 𝔥) : R.lieAlgebra))
  have hW : ∀ o, W o ≤ D.eigenspace (ev o) := by
    rintro (_ | β) x hx
    · rw [Module.End.mem_eigenspace_iff]
      show D x = (0 : ℂ) • x
      rw [zero_smul]
      exact RealReductiveGroup.lie_tmul_eq_zero_of_mem_range h𝔥.1 _ hx
    · rw [Module.End.mem_eigenspace_iff]
      exact (RealReductiveGroup.mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hx _
  have htop : ⊤ ≤ ⨆ o, W o := by
    rw [iSup_option]
    exact RealReductiveGroup.top_le_range_sup_iSup_cartanRootSpace h𝔥 (fun β : ι => β.1)
      fun β hβ => ⟨⟨β, hβ⟩, rfl⟩
  have hv := mem_biSup_of_mem_eigenspace D W ev hW htop (one_tmul_mem_eigenspace hSplit hX H₁)
  suffices hle : (⨆ (o) (_ : ev o = (α H₁ : ℂ)), W o) ≤
      ⨆ β ∈ Φ.filter (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β), R.cartanRootSpace 𝔥 β from hle hv
  refine iSup₂_le fun o ho => ?_
  rcases o with _ | ⟨β, hβ⟩
  · simp only [ev, Option.elim] at ho
    exact absurd (Complex.ofReal_eq_zero.mp ho.symm) hα0
  · simp only [ev, Option.elim] at ho
    have he : P.restrictedRoot hSplit β H₁ = α H₁ := by
      rw [cartanRoot_splitToCartan hSplit h𝔥 hβ] at ho
      exact_mod_cast ho
    have hpos : 0 < (β (P.splitToCartan hSplit P.regularElement)).re := by
      rw [← restrictedRoot_apply, hgen β hβ he]
      exact hα.2
    have hβi : ¬ R.IsImaginaryCartanRoot 𝔥 β := fun h => hpos.ne' (h.2 _)
    have hβΦ : β ∈ Φ := by
      rcases (hΦ.1 β).1 hβ with h | h
      · exact h
      · exfalso
        have hni : ¬ R.IsImaginaryCartanRoot 𝔥 (-β) := fun hi => by
          have h' := hi.2 (P.splitToCartan hSplit P.regularElement)
          rw [LinearMap.neg_apply, Complex.neg_re, neg_eq_zero] at h'
          exact hpos.ne' h'
        have h' := hadapt (-β) h hni _ (coe_splitToCartan hSplit _)
        rw [LinearMap.neg_apply, Complex.neg_re] at h'
        linarith
    exact le_iSup₂_of_le β (Finset.mem_filter.2 ⟨hβΦ, hβi⟩) le_rfl

open Classical in
include hSplit hadapt in
/-- **The complexified nilradical** is the sum of the root spaces of the nonimaginary roots in
`Φ`. -/
theorem range_baseChange_eq_biSup (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) :
    LinearMap.range ((P.lieNilradical.subtype).baseChange ℂ) =
      ⨆ β ∈ Φ.filter (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β), R.cartanRootSpace 𝔥 β := by
  set S := ⨆ β ∈ Φ.filter (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β), R.cartanRootSpace 𝔥 β
  refine le_antisymm ?_ (iSup₂_le fun β hβ => cartanRootSpace_le_range hSplit hadapt h𝔥
    (Finset.mem_filter.1 hβ).1 ((hΦ.1 β).2 (Or.inl (Finset.mem_filter.1 hβ).1))
    (Finset.mem_filter.1 hβ).2)
  have hQ : P.nilradical ≤ ((S.restrictScalars ℝ).comap
      (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)).map R.lieAlgebra.toSubmodule.subtype := by
    refine iSup₂_le fun α hα Y hY => ?_
    have hYl : Y ∈ R.lieAlgebra := (P.mem_rootSpace.1 hY).1
    exact ⟨⟨Y, hYl⟩, one_tmul_mem_biSup hSplit hadapt h𝔥 hΦ hα (X := ⟨Y, hYl⟩) hY, rfl⟩
  have hgen : ∀ X : P.lieNilradical, (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) ∈ S := by
    intro X
    obtain ⟨X', hX', he⟩ := hQ (show ((X : R.lieAlgebra) : 𝔸) ∈ P.nilradical from X.2)
    have h : X' = (X : R.lieAlgebra) := Subtype.ext he
    rw [← h]
    exact hX'
  rintro _ ⟨y, rfl⟩
  induction y using TensorProduct.inductionOn with
  | tmul c X =>
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply]
    have h := S.smul_mem c (hgen X)
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

end Adapted

/-- `Tr(ad Y | 𝔫) = 2 ρ_P(Y)`, with `𝔫` viewed in `𝔤`. -/
theorem trace_lieNilradicalAd (Y : P.splitPart) :
    LinearMap.trace ℝ P.lieNilradical (lieNilradicalAd hSplit Y) = 2 * P.rho Y := by
  rw [← LinearMap.trace_conj' (lieNilradicalAd hSplit Y) P.lieNilradicalEquiv,
    ← P.trace_nilradicalAd Y]
  congr 1

/-- `ad(1 ⊗ Y)` on `𝔤_ℂ`, for `Y ∈ 𝔞`. -/
abbrev splitAdComplex (Y : P.splitPart) : Module.End ℂ R.complexLieAlgebra :=
  LieAlgebra.ad ℂ R.complexLieAlgebra
    ((1 : ℂ) ⊗ₜ[ℝ] ((P.splitToCartan hSplit Y : 𝔥) : R.lieAlgebra))

theorem splitAdComplex_baseChange (Y : P.splitPart) (y : ℂ ⊗[ℝ] P.lieNilradical) :
    splitAdComplex hSplit Y ((P.lieNilradical.subtype).baseChange ℂ y) =
      (P.lieNilradical.subtype).baseChange ℂ ((lieNilradicalAd hSplit Y).baseChange ℂ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul c X =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **`Tr(ad(1 ⊗ Y) | 𝔫_ℂ) = 2 ρ_P(Y)`.** -/
theorem trace_splitAdComplex_restrict_range (Y : P.splitPart)
    (hp : Set.MapsTo (splitAdComplex hSplit Y)
      (LinearMap.range ((P.lieNilradical.subtype).baseChange ℂ))
      (LinearMap.range ((P.lieNilradical.subtype).baseChange ℂ))) :
    LinearMap.trace ℂ _ ((splitAdComplex hSplit Y).restrict hp) = ((2 * P.rho Y : ℝ) : ℂ) := by
  have hinj : Function.Injective ((P.lieNilradical.subtype).baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) P.lieNilradical.subtype
      Subtype.val_injective
  let E := LinearEquiv.ofInjective _ hinj
  have hconj : (splitAdComplex hSplit Y).restrict hp =
      E.conj ((lieNilradicalAd hSplit Y).baseChange ℂ) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := E.surjective x
    refine Subtype.ext ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact splitAdComplex_baseChange hSplit Y y
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_baseChange, trace_lieNilradicalAd,
    Complex.coe_algebraMap]

section Adapted

variable (h𝔥 : R.IsThetaStableCartan 𝔥) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
  (hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
    ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re)

open Classical in
include hSplit hadapt h𝔥 hΦ in
/-- The nonimaginary roots of `Φ` sum to `2 ρ_P` on `𝔞`. -/
theorem sum_nonimaginary_cartanRoot_splitToCartan (Y : P.splitPart) :
    ∑ β ∈ Φ.filter (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β), β (P.splitToCartan hSplit Y) =
      ((2 * P.rho Y : ℝ) : ℂ) := by
  set s := Φ.filter (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β)
  have hf : ∀ β : 𝔥 →ₗ[ℝ] ℂ, Set.MapsTo (splitAdComplex hSplit Y) (R.cartanRootSpace 𝔥 β)
      (R.cartanRootSpace 𝔥 β) := fun β x hx => by
    have h := (RealReductiveGroup.mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hx
      (P.splitToCartan hSplit Y)
    show ⁅(1 : ℂ) ⊗ₜ[ℝ] ((P.splitToCartan hSplit Y : 𝔥) : R.lieAlgebra), x⁆ ∈ _
    rw [h]
    exact Submodule.smul_mem _ _ hx
  have hind : iSupIndep fun i : s => R.cartanRootSpace 𝔥 i :=
    RealReductiveGroup.iSupIndep_cartanRootSpace_comp h𝔥.1
      (r := fun i : s => (i : 𝔥 →ₗ[ℝ] ℂ)) Subtype.val_injective
  have h := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup s hind hf _
    (range_baseChange_eq_biSup hSplit hadapt h𝔥 hΦ)
  rw [trace_splitAdComplex_restrict_range] at h
  rw [h]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hroot : R.IsCartanRoot 𝔥 β := (hΦ.1 β).2 (Or.inl (Finset.mem_filter.1 hβ).1)
  have hid : (splitAdComplex hSplit Y).restrict (hf β) =
      β (P.splitToCartan hSplit Y) • LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext
      ((RealReductiveGroup.mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp x.2 _)
  rw [hid, map_smul, LinearMap.trace_id,
    R.finrank_cartanRootSpace_eq_one h𝔥 hroot, Nat.cast_one, smul_eq_mul,
    mul_one]

open Classical in
include hSplit hadapt h𝔥 hΦ in
/-- **The roots of an adapted positive system sum to `2 ρ_P` on `𝔞`**:
`∑_{β ∈ Φ} β(Y) = 2 ρ_P(Y)` for `Y ∈ 𝔞`. -/
theorem sum_cartanRoot_splitToCartan (Y : P.splitPart) :
    ∑ β ∈ Φ, β (P.splitToCartan hSplit Y) = ((2 * P.rho Y : ℝ) : ℂ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Φ (fun β => ¬ R.IsImaginaryCartanRoot 𝔥 β),
    sum_nonimaginary_cartanRoot_splitToCartan hSplit h𝔥 hΦ hadapt Y, Finset.sum_eq_zero,
    add_zero]
  intro β hβ
  have hβi := not_not.1 (Finset.mem_filter.1 hβ).2
  rw [cartanRoot_splitToCartan hSplit h𝔥 hβi.1 Y, restrictedRoot_apply, hβi.2,
    Complex.ofReal_zero]

include hSplit hadapt h𝔥 hΦ in
/-- **`ρ_Φ = ρ_P` on `𝔞`** for a positive system `Φ` adapted to `P`. -/
theorem rhoFunctional_splitToCartan (Y : P.splitPart) :
    R.rhoFunctional 𝔥 Φ (P.splitToCartan hSplit Y) = (P.rho Y : ℂ) := by
  classical
  rw [RealReductiveGroup.rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply,
    sum_cartanRoot_splitToCartan hSplit h𝔥 hΦ hadapt Y, Complex.real_smul]
  push_cast
  ring

end Adapted

end Split

end ParabolicPair

end Langlands.RealReductive
