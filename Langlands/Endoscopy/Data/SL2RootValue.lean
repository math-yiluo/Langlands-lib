import Langlands.Endoscopy.Data.SL2CorootRestriction
import Langlands.Endoscopy.TransferFactor.MWRoot
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # The elliptic SL₂ dual root value -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open LocalDuality TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v

/-- In rank one, reducedness and integral generation by the coroots imply that
each individual coroot generates the cocharacter lattice. -/
theorem coroot_generates_of_rankOne {X Y J : Type*} [Finite J] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum J X Y) [P.IsReduced] (e : Y ≃+ ℤ) (hspan : P.corootSpan ℤ = ⊤)
    (j : J) (y : Y) : ∃ n : ℤ, n • P.coroot j = y := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have h : P.corootSpan ℤ ≤ Submodule.span ℤ {P.coroot j} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hdep : ¬ LinearIndependent ℤ ![P.coroot k, P.coroot j] := by
      intro hli
      have hcard := (hli.map' e.toIntLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.injective)).fintype_card_le_finrank
      norm_num at hcard
    have hj : P.coroot j ∈ Submodule.span ℤ {P.coroot j} :=
      Submodule.subset_span (Set.mem_singleton _)
    have he : P.coroot k = P.coroot j ∨ P.coroot k = -P.coroot j :=
      RootPairing.IsReduced.eq_or_eq_neg (P := P.flip) k j hdep
    rcases he with he | he
    · rw [he]
      exact hj
    · rw [he]
      exact Submodule.neg_mem _ hj
  rw [hspan] at h
  exact Submodule.mem_span_singleton.mp (h (Submodule.mem_top : y ∈ (⊤ : Submodule ℤ Y)))

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
  (i : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)

/-- The coordinate at `τ` on the torus matched to the quadratic norm-one torus. -/
def matchedCoordinate : a.lattice K ≃+ ℤ :=
  (cocharacterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso i)).trans
    (quadraticCoordinate F E K h₂ τ)

local notation "cτ" => matchedCoordinate F E K h₂ τ a i
local notation "eT" => quadraticMatchedTorus F E K h₂ τ q hq a i

theorem matchedCoordinate_generator (y : a.lattice K)
    (hy : ∀ x, ∃ n : ℤ, n • y = x) : cτ y = 1 ∨ cτ y = -1 := by
  obtain ⟨n, hn⟩ := hy ((cτ).symm 1)
  have h := congrArg (cτ) hn
  rw [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_comm] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

theorem quadraticMatchedTorus_sT_apply (y : a.lattice K) :
    (eT).sT (ofAdd y) = (-1 : ℂˣ) ^ cτ y := by
  rw [quadraticMatchedTorus_sT, torusDualMap_apply, quadraticKappa_apply]
  rfl

theorem quadraticMatchedTorus_sT_generator (y : a.lattice K)
    (hy : ∀ x, ∃ n : ℤ, n • y = x) : (eT).sT (ofAdd y) = -1 := by
  rw [quadraticMatchedTorus_sT_apply]
  rcases matchedCoordinate_generator F E K h₂ τ a i y hy with h | h <;> simp [h]

/-- On a reduced rank-one datum with integral coroot span, every dual root
has value `-1` at the transported endoscopic element. -/
theorem quadratic_dualRootValue {X : Type u} [AddCommGroup X] {J : Type*} [Finite J]
    (P : RootDatum J X (a.lattice K)) [P.IsReduced] (hspan : P.corootSpan ℤ = ⊤)
    {α : X} (hα : α ∈ Set.range P.root) : dualRootValue P (eT).sT α = -1 := by
  obtain ⟨j, rfl⟩ := hα
  rw [dualRootValue_root]
  exact quadraticMatchedTorus_sT_generator F E K h₂ τ q hq a i _
    (coroot_generates_of_rankOne P (cτ) hspan j)

end Langlands.Endoscopy.Data.SL2EllipticTorus
