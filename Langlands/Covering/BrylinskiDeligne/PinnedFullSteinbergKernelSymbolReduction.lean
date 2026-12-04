import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements
import Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoKernelStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement
import Langlands.GroupScheme.SimplyConnected.FactorCartanComponent
import Langlands.GroupScheme.Reductive.AbsoluteFiniteCartanProof
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyModel
import Langlands.KTheory.MilnorK2Finite

/-!
# Reduction of the kernel symbol of the full pinned Steinberg group to the factors

For a split simply connected group `G` with a pinning `p`, a Chevalley model `M` and a
Weyl-invariant quadratic form `Q` on the cocharacters, this module constructs a homomorphism from
the kernel of the full Steinberg projection to Milnor `K₂` sending the torus defect `d_α(a, b)`
to `{a, b} ^ Q(α^∨)` (`PinnedFullSteinbergKernelSymbolStatement`), assuming four statements:
the rank-one Steinberg statement, Matsumoto's kernel theorem and universality in rank at least
two, and universality of the full Steinberg projection. The main theorem
`pinnedFullSteinbergKernelSymbol_of` takes these four propositions as hypotheses; this file does
not prove them.

Over a finite field Milnor `K₂` is trivial, and the trivial homomorphism works. Over an infinite
field the homomorphism is a product over the almost-simple factors of `G`:

* `factorForm`: `Q` restricted along the cocharacters of a factor torus is a Weyl-invariant form
  of the factor, with the same values on coroots (`factorForm_coroot`).
* `exists_factor_kernelHom`: for each factor, the Steinberg group of the factor gives a kernel
  homomorphism with Matsumoto's normalization (rank one: the rank-one Steinberg presentation;
  higher rank: Matsumoto's kernel theorem and universality), transferred to the full Steinberg
  group along the projection to the factor. It takes the value `{a, b} ^ Q(α^∨)` on the torus
  defects of the roots of that factor and `1` on the others.
* `pinnedFullSteinbergKernelSymbol_of`: the product of these homomorphisms, assuming the
  rank-one statement, Matsumoto's kernel statement and universality in rank at least two, and
  universality of the full Steinberg projection.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbol

section FactorForm

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) {i : D.Index}
  (F : D.FactorMaximalTorus p.inclusion i)
  {K : Type u} {R : RootDatum K (characterLattice F.torus) (cocharacterLattice F.torus)}
  (hR : IsRootDatumOf F.subgroupHom R) [Finite K] [R.IsReduced]

local instance factorAffine : IsAffineHom (D.factor i).X.hom :=
  (D.isSimplyConnected i).isSemisimple.isConnectedReductive.isAffineHom

/-- Cocharacters of the factor torus carried to the ambient torus. -/
def cocharacterMap : cocharacterLattice F.torus →ₗ[ℤ] cocharacterLattice p.torus :=
  (Preadditive.rightComp _ F.torusHom).toIntLinearMap

theorem cocharacterMap_apply (y : cocharacterLattice F.torus) :
    cocharacterMap p D F y = y ≫ F.torusHom :=
  rfl

omit [Finite K] [R.IsReduced] in
/-- The pairing of a factor root with a factor cocharacter is the pairing of the same ambient
root with the cocharacter carried to the ambient torus. -/
theorem root'_apply_cocharacterMap (b : K) (y : cocharacterLattice F.torus) :
    R.root' b y =
      p.rootDatum.root'
        (F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hR b)
        (cocharacterMap p D F y) := by
  change R.toLinearMap (R.root b) y = p.rootDatum.toLinearMap (p.rootDatum.root _) _
  rw [hR.1, p.isRootDatum.1]
  change gmEndEquiv k (y ≫ R.root b) = gmEndEquiv k ((y ≫ F.torusHom) ≫ _)
  rw [Category.assoc, F.rootIndex_restrict D hG p hR b]

/-- The quadratic form of the factor obtained by restricting `Q` along the cocharacters of the
factor torus. It is invariant under the Weyl group of the factor. -/
def factorForm (hsc : IsSimplyConnected G) (Q : WeylInvariantQuadraticForm p) :
    WeylInvariantQuadraticForm (F.inducedPinning D hG p hR) where
  form := Q.form.comp (cocharacterMap p D F)
  weyl_invariant := by
    rw [isWeylInvariant_iff_coreflection]
    intro b y
    change Q.form (cocharacterMap p D F (R.coreflection b y)) = Q.form (cocharacterMap p D F y)
    rw [RootPairing.coreflection_apply, map_sub, map_zsmul, root'_apply_cocharacterMap p D hG F hR,
      cocharacterMap_apply p D F (R.coroot b),
      F.coroot_comp_torusHom D hG p hR hsc b,
      ← RootPairing.coreflection_apply]
    exact (isWeylInvariant_iff_coreflection p Q.form).mp Q.weyl_invariant _ _

/-- The restricted form takes the value of `Q` at the ambient coroot on the coroot of a
factor root. -/
theorem factorForm_coroot (hsc : IsSimplyConnected G) (Q : WeylInvariantQuadraticForm p)
    (b : K) :
    (factorForm p D hG F hR hsc Q).form (R.coroot b) =
      Q.form (p.rootDatum.coroot
        (F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hR b)) := by
  change Q.form (cocharacterMap p D F (R.coroot b)) = _
  rw [cocharacterMap_apply, F.coroot_comp_torusHom D hG p hR hsc b]

end FactorForm

section Factor

open PinnedFullSteinbergFactorKernel

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {L : ChevalleyLieData p.rootDatum p.base} (M : L.toChevalleyData.ChevGroup k)

local instance : p.rootDatum.IsReduced := p.isReduced

open Classical in
/-- For each almost-simple factor, the kernel of the full Steinberg projection maps to Milnor
`K₂` by `{a, b} ^ Q(α^∨)` on the torus defects of the roots of that factor and trivially on the
torus defects of the other roots. -/
theorem exists_factor_kernelHom
    (hrank1 : PinnedRankOneSteinbergStatement.{u, u})
    (hmats : PinnedHigherRankMatsumotoKernelStatement.{u})
    (hhr : PinnedHigherRankSteinbergUniversalStatement.{u, u})
    (hsc : IsSimplyConnected G) (D : SimplyConnectedAlmostSimpleProduct G)
    (Q : WeylInvariantQuadraticForm p) [Infinite k] (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (h : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection p M)) (i : D.Index) :
    ∃ ψ : (pinnedFullSteinbergProjection p M).ker →* MilnorK2 k, ∀ α a b,
      ψ (fullDefect p M α a b) =
        if D.rootDatumFactorIndex hsc.isSemisimple p.isSplitTorus p.inclusion p.isMaximalTorus
            p.isRootDatum α = i then
          MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot α)
        else 1 := by
  classical
  let hG := hsc.isSemisimple
  let F := D.factorMaximalTorus hG.isConnectedReductive p.inclusion p.isSplitTorus
    p.isMaximalTorus i
  let hA := (D.isSimplyConnected i).isSemisimple.isConnectedReductive
  let : IsAffineHom (D.factor i).X.hom := hA.isAffineHom
  let : Smooth (D.factor i).X.hom := hA.smooth
  obtain ⟨K, hK, R, hR, hred⟩ :=
    rootDatumExistence k (D.factor i) hA F.torus F.split F.subgroupHom F.isMaximalTorus
  let : Finite K := hK
  let : R.IsReduced := hred
  let q := F.inducedPinning D hG p hR
  let : q.rootDatum.IsReduced := q.isReduced
  let M₁ := q.chevalleyGroup
  let : IsClosedImmersion F.subgroupHom.hom.hom.left := F.isMaximalTorus.2.1
  have hcart := hR.finiteIndecomposableCartan (D.isAlmostSimple i) F.split F.isMaximalTorus q.base
  have key : ∃ (r : SteinbergRank)
      (h₁ : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection q M₁ r))
      (φ₁ : (pinnedSteinbergProjection q M₁ r).ker →* MilnorK2 k), ∀ b x y,
        φ₁ (PinnedSteinbergDefect.defect q M₁ r b x y) =
          MilnorK2.symbol k x y ^ (factorForm p D hG F hR hsc Q).form (R.coroot b) := by
    have hne : q.base.support.Nonempty := by
      obtain ⟨b⟩ := hcart.1
      exact ⟨b.val, b.property⟩
    rcases Nat.lt_or_ge q.base.support.card 2 with hlt | hge
    · have hcard : q.base.support.card = 1 := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨-, hM, hU⟩ := hrank1 k (D.factor i) q (D.isSimplyConnected i) hcard M₁
      have h₁ := hU (Or.inl ‹Infinite k›)
      obtain ⟨φ₁, hφ₁⟩ := PinnedSteinbergDefect.exists_normalized_kernelHom q M₁ .one h₁
        (factorForm p D hG F hR hsc Q) hcart.2.2 v hv _
        ⟨hM.1, hM.2.imp fun e he α hα => he α hα.1⟩
        (SymplecticSteinbergK2.toMilnorK2 k) SymplecticSteinbergK2.toMilnorK2_symbol
      exact ⟨.one, h₁, φ₁, hφ₁⟩
    · have h₁ := hhr k (D.factor i) q (D.isSimplyConnected i) hcart.2.2 hge
        (Or.inl ‹Infinite k›) M₁
      have hm := hmats k (D.factor i) q (D.isSimplyConnected i) hcart.2.2 hge ‹Infinite k› M₁
      by_cases hC : ∃ n : ℕ, 2 ≤ n ∧ Langlands.LinearAlgebra.FiniteCartanMatrix.HasCartanMatrix
          q.base.cartanMatrix (CartanMatrix.C n)
      · obtain ⟨φ₁, hφ₁⟩ := PinnedSteinbergDefect.exists_normalized_kernelHom q M₁ .atLeastTwo
          h₁ (factorForm p D hG F hR hsc Q) hcart.2.2 v hv _ (hm.1 hC)
          (SymplecticSteinbergK2.toMilnorK2 k) SymplecticSteinbergK2.toMilnorK2_symbol
        exact ⟨.atLeastTwo, h₁, φ₁, hφ₁⟩
      · obtain ⟨φ₁, hφ₁⟩ := PinnedSteinbergDefect.exists_normalized_kernelHom q M₁ .atLeastTwo
          h₁ (factorForm p D hG F hR hsc Q) hcart.2.2 v hv _ (hm.2 hC)
          (MonoidHom.id _) (fun _ _ => rfl)
        exact ⟨.atLeastTwo, h₁, φ₁, hφ₁⟩
  obtain ⟨r, h₁, φ₁, hφ₁⟩ := key
  refine ⟨CentralExtensionKernelTransfer.kernelHom h₁.isCentralExtension φ₁
    (rationalPoints.map (D.projection i)) h, fun α a b => ?_⟩
  split_ifs with hα
  · obtain ⟨c, rfl⟩ := F.rootIndex_surjective D hG p.isSplitTorus p.inclusion p.isMaximalTorus
      p.isRootDatum hR hα
    rw [← factorForm_coroot p D hG F hR hsc Q c]
    exact kernelHom_fullDefect_factor p M D hG F hR M₁ r h h₁ φ₁ c v hv _ (hφ₁ c) a b
  · exact kernelHom_fullDefect_other_factor p M D hG q M₁ r h h₁ φ₁ hα v hv a b

end Factor

section Main

open PinnedFullSteinbergFactorKernel

/-- The kernel symbol of the full pinned Steinberg group follows from the rank-one Steinberg
presentation, Matsumoto's kernel theorem and universality in rank at least two, and universality
of the full Steinberg projection; over a finite field Milnor `K₂` is trivial
(`MilnorK2.eq_one_of_finite`). -/
theorem pinnedFullSteinbergKernelSymbol_of
    (hrank1 : PinnedRankOneSteinbergStatement.{u, u})
    (hmats : PinnedHigherRankMatsumotoKernelStatement.{u})
    (hhr : PinnedHigherRankSteinbergUniversalStatement.{u, u})
    (hfull : PinnedFullSteinbergUniversalStatement.{u, u}) :
    PinnedFullSteinbergKernelSymbolStatement.{u} := by
  classical
  intro k _ G _ p hsc L M Q
  by_cases hk : Finite k
  · exact ⟨1, fun α a b => (MilnorK2.eq_one_of_finite _).symm⟩
  have : Infinite k := not_finite_iff_infinite.mp hk
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  have h0 : v₀ ≠ 0 := fun h => hv₀ (by simp [h])
  let v : kˣ := Units.mk0 v₀ h0
  have hv : (v : k) ^ 2 ≠ 1 := by
    rw [sq, Units.val_mk0]
    intro h
    rcases mul_self_eq_one_iff.mp h with h | h <;> exact hv₀ (by simp [h])
  have h := hfull k G p hsc (Or.inl this) M
  let D := hsc.almostSimpleProduct
  choose ψ hψ using fun i : D.Index =>
    exists_factor_kernelHom p M hrank1 hmats hhr hsc D Q v hv h i
  let : Fintype D.Index := Fintype.ofFinite _
  refine ⟨∏ i, ψ i, fun α a b => ?_⟩
  change (∏ i, ψ i) (fullDefect p M α a b) = _
  rw [MonoidHom.finsetProd_apply]
  simp only [hψ, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

end Main

end Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbol
