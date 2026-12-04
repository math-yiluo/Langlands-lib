import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoKernelStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergPresentationStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement
import Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergStatement
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefectComparison
import Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData
import Langlands.KTheory.MilnorK2Finite

/-! # Kernel data for the Steinberg group of a simple simply connected derived cover

Let `p` be a split pinning of `G` over a field `k`, let `C → D → G` be the simply connected
derived cover and let `q` be a pinning of `C` on the full preimage of the pinned torus of `p`.

* `coverCocharacterMap`: postcomposition with the torus map of the cover, from the
  cocharacters of the torus of `C` to those of the pinned torus of `G`. It carries coroots to
  the matched coroots and commutes with the simple coreflections.
* `coverForm`: a Weyl-invariant quadratic form `Q` on the cocharacters of `G`, pulled back to
  the cocharacters of `C`. Its value at a coroot of `C` is `Q` at the matched coroot of `G`.
* `exists_kernelSymbol`: when the Steinberg projection of `C` is a universal central extension
  and a Matsumoto comparison holds at the long simple roots, some homomorphism from its kernel
  to `K₂(k)` sends the torus defect of every root `α` to `{a, b} ^ Q(α^∨)`.
* `nonempty_kernelData_atLeastTwo` and `nonempty_kernelData_one`: the hypotheses
  `KernelData` of the Steinberg-side construction of the cover hold when the root system of
  `C` is irreducible, for rank at least two over an infinite field or a finite field with
  more than four elements, and for rank one over an infinite field or a finite field with
  more than four elements and not nine. Over a finite field the symbol is trivial because
  `K₂` of a finite field is trivial.

The presentation, universality and Matsumoto comparisons of the pinned Steinberg group enter as
the hypotheses `PinnedHigherRankSteinbergPresentationStatement`,
`PinnedHigherRankSteinbergUniversalStatement`, `PinnedHigherRankMatsumotoKernelStatement` and
`PinnedRankOneSteinbergStatement`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)

local notation "coverChoice" => p.derivedCoverChoice d π h

section Form

/-- Postcomposition with the torus map of the cover, from the cocharacters of the torus of `C`
to those of the pinned torus of `G`. -/
def coverCocharacterMap :
    cocharacterLattice q.pinning.torus →ₗ[ℤ] cocharacterLattice p.torus :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun ν => ν ≫ (q.torusIso.hom ≫ (coverChoice).scToTorus)
      map_zero' := by simp
      map_add' := fun ν₁ ν₂ => Preadditive.add_comp _ _ _ _ _ _ }

theorem coverCocharacterMap_apply (ν : cocharacterLattice q.pinning.torus) :
    coverCocharacterMap q ν = ν ≫ (q.torusIso.hom ≫ (coverChoice).scToTorus) :=
  rfl

/-- The cocharacter map carries each coroot of `C` to the matched coroot of `G`. -/
theorem coverCocharacterMap_coroot (α : q.pinning.rootIndex) :
    coverCocharacterMap q (q.pinning.rootDatum.coroot α) =
      p.rootDatum.coroot (q.indexEquiv α) :=
  q.coroot_eq α

/-- The matched root of `G` pairs with the image of a cocharacter as the root of `C` pairs with
the cocharacter. -/
theorem root'_coverCocharacterMap (α : q.pinning.rootIndex)
    (ν : cocharacterLattice q.pinning.torus) :
    p.rootDatum.root' (q.indexEquiv α) (coverCocharacterMap q ν) =
      q.pinning.rootDatum.root' α ν := by
  change p.rootDatum.toLinearMap _ _ = q.pinning.rootDatum.toLinearMap _ _
  rw [p.isRootDatum.1, q.pinning.isRootDatum.1, latticePairing_apply, latticePairing_apply,
    ← q.root_eq α, coverCocharacterMap_apply, Category.assoc]

/-- The cocharacter map intertwines the coreflections of matched roots. -/
theorem coverCocharacterMap_coreflection (α : q.pinning.rootIndex)
    (ν : cocharacterLattice q.pinning.torus) :
    coverCocharacterMap q (q.pinning.rootDatum.coreflection α ν) =
      p.rootDatum.coreflection (q.indexEquiv α) (coverCocharacterMap q ν) := by
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub, map_smul,
    root'_coverCocharacterMap, coverCocharacterMap_coroot]

/-- A Weyl-invariant quadratic form on the cocharacters of `G`, pulled back to the cocharacters
of the cover `C`. -/
def coverForm (Q : WeylInvariantQuadraticForm p) : WeylInvariantQuadraticForm q.pinning where
  form := Q.form.comp (coverCocharacterMap q)
  weyl_invariant := by
    rw [isWeylInvariant_iff_coreflection]
    intro α ν
    rw [QuadraticMap.comp_apply, QuadraticMap.comp_apply, coverCocharacterMap_coreflection]
    exact (isWeylInvariant_iff_coreflection p Q.form).1 Q.weyl_invariant _ _

/-- The pulled-back form at a coroot of `C` is the form at the matched coroot of `G`. -/
theorem coverForm_coroot (Q : WeylInvariantQuadraticForm p) (α : q.pinning.rootIndex) :
    (coverForm q Q).form (q.pinning.rootDatum.coroot α) =
      Q.form (p.rootDatum.coroot (q.indexEquiv α)) := by
  change Q.form (coverCocharacterMap q _) = _
  rw [coverCocharacterMap_coroot]

end Form

/-- Over an infinite field some unit has square different from `1`. -/
theorem exists_unit_sq_ne_one_of_infinite (F : Type*) [Field F] [Infinite F] :
    ∃ v : Fˣ, (v : F) ^ 2 ≠ 1 := by
  classical
  obtain ⟨x, -, hx⟩ :=
    (Set.infinite_univ (α := F)).exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  refine ⟨Units.mk0 x hx.1, ?_⟩
  rw [Units.val_mk0, Ne, sq_eq_one_iff]
  exact not_or.2 hx.2

/-- A matrix indexed by a type with one element is indecomposable. -/
theorem isIndecomposable_of_card_eq_one {m R : Type*} [Fintype m] [Zero R] (A : Matrix m m R)
    (hm : Fintype.card m = 1) : A.IsIndecomposable := by
  intro i j _ _ _ e _
  have he := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hm] at he
  omega

section Kernel

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

/-- When the Steinberg projection of the cover is a universal central extension and a Matsumoto
comparison holds at the long simple roots, with a coefficient map to `K₂(k)` sending symbols to
symbols, some homomorphism from the kernel to `K₂(k)` sends the torus defect of every root `α`
to `{a, b} ^ Q(α^∨)` for the matched coroot `α^∨` of `G`. -/
theorem exists_kernelSymbol (r : SteinbergRank) (Q : WeylInvariantQuadraticForm p)
    (hU : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection q.pinning M r))
    (hI : q.pinning.base.cartanMatrix.IsIndecomposable) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    {A : Type*} [CommGroup A] (c : kˣ → kˣ → A)
    (hM : SteinbergGroup.HasMatsumotoKernel (pinnedSteinbergProjection q.pinning M r)
      {α | α ∈ q.pinning.base.support ∧ ∀ j,
        (q.pinning.rootDatum.pairing j α).natAbs ≤ (q.pinning.rootDatum.pairing α j).natAbs} c)
    (milnor : A →* MilnorK2 k) (hmilnor : ∀ a b, milnor (c a b) = MilnorK2.symbol k a b) :
    ∃ φ : (pinnedSteinbergProjection q.pinning M r).ker →* MilnorK2 k, ∀ α a b,
      φ ⟨_, torusDefect_mem_ker q M r α a b⟩ =
        MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α)) := by
  obtain ⟨φ, hφ⟩ := PinnedSteinbergDefect.exists_normalized_kernelHom q.pinning M r hU
    (coverForm q Q) hI v hv c hM milnor hmilnor
  refine ⟨φ, fun α a b => ?_⟩
  rw [← coverForm_coroot q Q α]
  exact hφ α a b

variable (Q : WeylInvariantQuadraticForm p)

/-- For a cover whose root system is irreducible of rank at least two, over an infinite field or
a finite field with more than four elements, the hypotheses `KernelData` hold for the Steinberg
group of rank at least two. -/
theorem nonempty_kernelData_atLeastTwo
    (hP : PinnedHigherRankSteinbergPresentationStatement.{u})
    (hU : PinnedHigherRankSteinbergUniversalStatement.{u, u})
    (hMK : PinnedHigherRankMatsumotoKernelStatement.{u})
    (hI : q.pinning.base.cartanMatrix.IsIndecomposable) (h2 : 2 ≤ q.pinning.base.support.card)
    (hk : Infinite k ∨ 4 < Nat.card k) :
    Nonempty (KernelData q M .atLeastTwo Q) := by
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  have huniv := hU k C q.pinning hC hI h2 hk M
  have hinj := (hP k C q.pinning hC hI h2 M).1
  rcases hk with hk | hk
  · obtain ⟨v, hv⟩ := exists_unit_sq_ne_one_of_infinite k
    have hM := hMK k C q.pinning hC hI h2 hk M
    by_cases hs : ∃ n : ℕ, 2 ≤ n ∧ Langlands.LinearAlgebra.FiniteCartanMatrix.HasCartanMatrix
        q.pinning.base.cartanMatrix (CartanMatrix.C n)
    · obtain ⟨φ, hφ⟩ := exists_kernelSymbol q M .atLeastTwo Q huniv hI v hv _ (hM.1 hs)
        (SymplecticSteinbergK2.toMilnorK2 k)
        (fun a b => SymplecticSteinbergK2.toMilnorK2_symbol a b)
      exact ⟨⟨huniv, φ, hφ, hinj⟩⟩
    · obtain ⟨φ, hφ⟩ := exists_kernelSymbol q M .atLeastTwo Q huniv hI v hv _ (hM.2 hs)
        (MonoidHom.id _) (fun _ _ => rfl)
      exact ⟨⟨huniv, φ, hφ, hinj⟩⟩
  · have : Finite k := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨⟨huniv, 1, fun _ _ _ => ?_, hinj⟩⟩
    rw [MonoidHom.one_apply]
    exact (MilnorK2.eq_one_of_finite _).symm

/-- For a cover with one simple root, over an infinite field or a finite field with more than
four elements and not nine, the hypotheses `KernelData` hold for the Steinberg group of rank
one. -/
theorem nonempty_kernelData_one (hR : PinnedRankOneSteinbergStatement.{u, u})
    (h1 : q.pinning.base.support.card = 1)
    (hk : Infinite k ∨ (4 < Nat.card k ∧ Nat.card k ≠ 9)) :
    Nonempty (KernelData q M .one Q) := by
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨hbij, hM, hUCE⟩ := hR k C q.pinning hC h1 M
  have huniv := hUCE hk
  rcases hk with hk | hk
  · obtain ⟨v, hv⟩ := exists_unit_sq_ne_one_of_infinite k
    have hI : q.pinning.base.cartanMatrix.IsIndecomposable :=
      isIndecomposable_of_card_eq_one _ (by rw [Fintype.card_coe, h1])
    obtain ⟨hc, e, he⟩ := hM
    obtain ⟨φ, hφ⟩ := exists_kernelSymbol q M .one Q huniv hI v hv _
      ⟨hc, e, fun α hα => he α hα.1⟩ (SymplecticSteinbergK2.toMilnorK2 k)
      (fun a b => SymplecticSteinbergK2.toMilnorK2_symbol a b)
    exact ⟨⟨huniv, φ, hφ, hbij.1⟩⟩
  · have : Finite k := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨⟨huniv, 1, fun _ _ _ => ?_, hbij.1⟩⟩
    rw [MonoidHom.one_apply]
    exact (MilnorK2.eq_one_of_finite _).symm

/-- A choice of kernel data for a cover with irreducible root system of rank at least two. -/
def KernelData.ofAtLeastTwo
    (hP : PinnedHigherRankSteinbergPresentationStatement.{u})
    (hU : PinnedHigherRankSteinbergUniversalStatement.{u, u})
    (hMK : PinnedHigherRankMatsumotoKernelStatement.{u})
    (hI : q.pinning.base.cartanMatrix.IsIndecomposable) (h2 : 2 ≤ q.pinning.base.support.card)
    (hk : Infinite k ∨ 4 < Nat.card k) :
    KernelData q M .atLeastTwo Q :=
  Classical.choice (nonempty_kernelData_atLeastTwo q M Q hP hU hMK hI h2 hk)

/-- A choice of kernel data for a cover with one simple root. -/
def KernelData.ofOne (hR : PinnedRankOneSteinbergStatement.{u, u})
    (h1 : q.pinning.base.support.card = 1)
    (hk : Infinite k ∨ (4 < Nat.card k ∧ Nat.card k ≠ 9)) :
    KernelData q M .one Q :=
  Classical.choice (nonempty_kernelData_one q M Q hR h1 hk)

end Kernel

end Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData
