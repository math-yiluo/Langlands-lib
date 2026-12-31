import Langlands.Stabilization.Local.WeightedPadic.ChamberRay
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof
import Langlands.BruhatTits.RationalPoints.CentralNormKernelCompactnessProof

/-! # Contraction by central points with prescribed twisted heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances

section Period

universe u
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} {θ : G ≅ G}

/-- One positive power of character pullback is the identity on all rational
characters, since geometrically inner automorphisms act trivially on them. -/
theorem characterRestrict_periodic (hθ : FiniteGeometricOuterOrder θ) :
    ∃ n : ℕ, 0 < n ∧ ∀ χ : rationalCharacters G, (characterRestrict θ.hom)^[n] χ = χ := by
  let b := GroupScheme.baseChange (toAlgebraicClosure k)
  let p := fun n : ℕ => (fun e : b.obj G ≅ b.obj G => e ≪≫ b.mapIso θ)^[n] (Iso.refl _)
  have hp (n : ℕ) (χ : rationalCharacters G) :
      b.map (((characterRestrict θ.hom)^[n] χ).toMul) = (p n).hom ≫ b.map χ.toMul := by
    induction n generalizing χ with
    | zero => exact (Category.id_comp _).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, characterRestrict_apply, Functor.map_comp]
      have hs : p (n + 1) = p n ≪≫ b.mapIso θ := Function.iterate_succ_apply' _ _ _
      rw [hs, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  obtain ⟨n, hn, z, hz⟩ := hθ
  refine ⟨n, hn, fun χ => ?_⟩
  apply Additive.toMul.injective
  apply hom_eq_of_baseChange (toAlgebraicClosure k)
  change b.map _ = b.map _
  rw [hp, show p n = (b.obj G).innerIso z from hz]
  apply (cancel_mono (Gm.baseChangeIso (toAlgebraicClosure k)).hom).mp
  rw [Category.assoc]
  exact DominantMultiple.innerIso_hom_comp_character z
    (Additive.ofMul (b.map χ.toMul ≫ (Gm.baseChangeIso (toAlgebraicClosure k)).hom))

/-- The sum of the first `n` pullbacks of a rational character. -/
def characterOrbitSum (θ : G ≅ G) (n : ℕ) (χ : rationalCharacters G) : rationalCharacters G :=
  ∑ j ∈ Finset.range n, (characterRestrict θ.hom)^[j] χ

theorem characterOrbitSum_fixed {n : ℕ} {χ : rationalCharacters G}
    (h : (characterRestrict θ.hom)^[n] χ = χ) :
    characterRestrict θ.hom (characterOrbitSum θ n χ) = characterOrbitSum θ n χ := by
  let g := fun j : ℕ => (characterRestrict θ.hom)^[j] χ
  have he : ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
    apply add_right_cancel (b := g 0)
    rw [← Finset.sum_range_succ', show g 0 = g n from h.symm, Finset.sum_range_succ]
  unfold characterOrbitSum
  rw [map_sum]
  simpa only [g, Function.iterate_succ_apply'] using he

/-- Invariant real functionals on rational characters are determined by
their values on the fixed characters. -/
theorem eq_zero_of_fixedCharacters (hθ : FiniteGeometricOuterOrder θ)
    (φ : rationalCharacters G →+ ℝ) (hinv : ∀ χ, φ (characterRestrict θ.hom χ) = φ χ)
    (hz : ∀ χ, characterRestrict θ.hom χ = χ → φ χ = 0) (χ : rationalCharacters G) :
    φ χ = 0 := by
  obtain ⟨n, hn, h⟩ := characterRestrict_periodic hθ
  have hsum := hz _ (characterOrbitSum_fixed (h χ))
  have he (j : ℕ) : φ ((characterRestrict θ.hom)^[j] χ) = φ χ := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hinv, ih]
  simp only [characterOrbitSum, map_sum, he, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end Period

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : S.toGrp ⟶ X.G} {t : S.toGrp ⟶ M.G}
  {ξ : cocharacterLattice S} {b : Fˣ}

/-- At a fixed point it suffices to test trivial height on fixed characters. -/
theorem mem_normKernel_of_fixedHeight {m : rationalPoints M.G}
    (hm : rationalPoints.mapEquiv M.α m = m)
    (hz : ∀ χ : Weighted.FixedCharacter M.α, (localHeight M.G m).toAdd χ.val = 0) :
    m ∈ rationalCommonNormKernel M.G := by
  have hi (χ : rationalCharacters M.G) : (localHeight M.G m).toAdd (characterRestrict M.α.hom χ) =
      (localHeight M.G m).toAdd χ := by
    apply Real.exp_injective
    rw [exp_localHeight, exp_localHeight, rationalCharacterEval_characterRestrict,
      show rationalPoints.map M.α.hom m = m from hm]
  have he := eq_zero_of_fixedCharacters M.D.finiteOrder (localHeight M.G m).toAdd hi
    (fun χ hχ => hz ⟨χ, hχ⟩)
  apply (mem_rationalCommonNormKernel _ m).mpr
  intro χ
  apply Units.ext
  apply NNReal.eq
  rw [fieldNormUnits_val, ← exp_localHeight, he, Real.exp_zero]
  rfl

/-- Fixed central Levi elements of the same twisted height have the same
contraction group in the ambient rational points. -/
theorem contractsBy_of_height_eq (L : SourceLevi X M) {x y : rationalPoints M.G}
    (hx : x ∈ Subgroup.center (rationalPoints M.G)) (hfx : rationalPoints.mapEquiv M.α x = x)
    (hy : y ∈ Subgroup.center (rationalPoints M.G)) (hfy : rationalPoints.mapEquiv M.α y = y)
    (he : ∀ χ : Weighted.FixedCharacter M.α,
      (localHeight M.G x).toAdd χ.val = (localHeight M.G y).toAdd χ.val)
    (u : rationalPoints X.G) : ContractsBy (L.L.chart.i x) u ↔ ContractsBy (L.L.chart.i y) u := by
  let K := schemeCenterPoints M.G ⊓ rationalCommonNormKernel M.G
  have hc : IsCompact (K : Set (rationalPoints M.G)) :=
    BruhatTits.RationalPoints.centralNormKernelCompactness F M.G M.D.reductive
  have hz : x⁻¹ * y ∈ K := by
    constructor
    · rw [show schemeCenterPoints M.G = Subgroup.center (rationalPoints M.G) from
        rationalCenterComparison F M.G M.D.reductive]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hy
    · apply mem_normKernel_of_fixedHeight (M := M) (by rw [map_mul, map_inv, hfx, hfy])
      intro χ
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv,
        AddMonoidHom.add_apply, AddMonoidHom.neg_apply, he χ, neg_add_cancel]
  have hK : IsCompact ((K.map L.L.chart.i.toMonoidHom) : Set (rationalPoints X.G)) :=
    hc.image L.L.chart.i.continuous
  have hcomm : Commute x (x⁻¹ * y) := (Subgroup.mem_center_iff.mp hx _).symm
  have h := ContractsBy.mul_iff (u := u) (hcomm.map L.L.chart.i.toMonoidHom) hK
    (Subgroup.mem_map.mpr ⟨_, hz, rfl⟩)
  rw [← map_mul, mul_inv_cancel_left] at h
  exact h.symm

/-- An integral multiple of the twisted height of a central fixed point
may be represented by an expanding central cocharacter value. Such a
cocharacter determines the contraction group of the point itself. -/
theorem central_contraction (L : SourceLevi X M) (ht : t ≫ L.L.levi ≫ L.L.incl = i)
    (hξ : IsCentral (CommGroupScheme.groupHom ξ ≫ t))
    (hfξ : (CommGroupScheme.groupHom ξ ≫ t) ≫ M.α.hom = CommGroupScheme.groupHom ξ ≫ t)
    (hb : 1 < LocalField.residueNormalizedAbsoluteValue F (b : F))
    {m : rationalPoints M.G} (hm : m ∈ Subgroup.center (rationalPoints M.G))
    (hfm : rationalPoints.mapEquiv M.α m = m) {k : ℕ} (hk : 0 < k)
    (he : ∀ χ : Weighted.FixedCharacter M.α, (k : ℝ) * (localHeight M.G m).toAdd χ.val =
      Real.log (LocalField.residueNormalizedAbsoluteValue F (b : F)) *
        (latticePairing S (rationalCharacters.equivCharacterLattice S (characterRestrict t χ.val)) ξ : ℝ))
    (u : rationalPoints X.G) :
    u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) ↔
      Tendsto (fun n : ℕ => (L.L.chart.i m)⁻¹ ^ n * u * (L.L.chart.i m) ^ n) atTop (𝓝 1) := by
  rw [chamberPoint_contracts L ht ξ hb]
  refine Iff.trans (contractsBy_of_height_eq L (chamberPoint_central hξ b)
    (chamberPoint_fixed hfξ b) (Subgroup.pow_mem _ hm k) (by rw [map_pow, hfm]) ?_ u) ?_
  · intro χ
    rw [chamberPoint_height, map_pow, toAdd_pow, AddMonoidHom.smul_apply,
      nsmul_eq_mul, he χ]
  · rw [map_pow]
    exact ContractsBy.pow_iff k hk

end Langlands.Stabilization.Local.WeightedPadic
