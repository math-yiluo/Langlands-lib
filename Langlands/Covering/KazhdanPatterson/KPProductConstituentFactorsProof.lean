import Langlands.Covering.KazhdanPatterson.KPProductConstituentFactorsStatement
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentralFlatten
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionConstituents
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionBlockSubquotients
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut

/-! # Irreducible subrepresentations and quotients of regrouped products

Proof of `KPProductConstituentFactorsStatement`. Let `R` be the relative normalized induction of
`τB` from the covered Levi of `C.flatten S` to that of `C`; by induction in stages the normalized
induction `IB` of `τB` is the normalized induction of `R`.

1. An irreducible genuine subrepresentation (quotient) `Z` of `IB` is a subrepresentation
   (quotient) of the normalized induction of an irreducible genuine subquotient `Y` of `R`.
2. The centre of the ambient cover acts on `R`, hence on `Y`, through `ω`. Since `Y` is
   irreducible it is admissible, so it is a metaplectic tensor product of irreducible genuine
   block representations, for `ω`.
3. The blockwise power compatibility of the `τS i` with `ω` holds, so the block factors may be
   replaced by irreducible subquotients of the normalized block inductions `IS i`.
4. Change the comparison data to `mC`.
-/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1600000 in
/-- **Constituents of regrouped products** (Kaplan–Lapid–Zou, Proposition 5.2(1) with relation
(5.3)). An irreducible genuine subrepresentation (quotient) of the normalized induction of the
flattened metaplectic tensor product `τB` is a subrepresentation (quotient) of the normalized
induction of a metaplectic tensor product, for `mC` and `ω`, of irreducible subquotients of the
normalized block inductions of the `τS i`. -/
theorem kpProductConstituentFactors : KPProductConstituentFactorsStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r C hC S hS φ hφ mS ωS τS hτS mC hB
    mB ω τB hτB IS IB IsFactorization Z hZ
  let : TopologicalSpace (G r).Extension := (D r).topology
  have hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹ := hilbertParameter_skew hζ hH
  have hrad := hilbertParameter_radical hζ hA hH
  have hskew' (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [hskew a b, inv_inv, inv_mul_cancel]
  have hg (s : ℕ) : steinbergKPCocycle (hc s) (ψ s) n hn hA H c = G s :=
    steinbergKPCocycle_eq_twist_zero (hc s) (ψ s) hn hA H c
  have hdiag (s : ℕ) (t v : Fin s → Fˣ) :
      (G s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
    rw [← hg s]
    exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
      (fun i x y => hψ s (TypeARoot.simple i) x y) hskew' t v
  have hr : 0 < r := by
    rw [← C.sum_eq]
    exact Finset.sum_pos (fun i _ => C.positive i) ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  -- comparison data with cochain one
  let m := kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew hr C
  let m₀ := kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew hr (C.flatten S)
  let mᵢ := fun i => kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew (C.positive i) (S i)
  have hm : ∀ g, m.cochain g = 1 := fun _ => rfl
  have hm₀ : ∀ g, m₀.cochain g = 1 := fun _ => rfl
  have hmᵢ : ∀ i g, (mᵢ i).cochain g = 1 := fun _ _ => rfl
  -- the flattened family and its rows
  let α : ∀ k : Fin (C.flatten S).length, KPFamilyRep K H c ε D ((C.flatten S).size k) :=
    fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hα : ∀ k, letI := (D ((C.flatten S).size k)).topology; (α k).obj.IsIrreducible :=
    fun k => hφ _ _
  have hnest : ∀ i, nestedRankRep C S K H c ε D α i = φ i := by
    intro i
    funext j
    apply eq_of_heq
    refine (nestedRankRep_heq C S K H c ε D α i j).trans ?_
    have key : ∀ p : (i : Fin C.length) × Fin (S i).length,
        HEq (φ (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2) (φ p.1 p.2) := by
      intro p
      rw [Equiv.symm_apply_apply]
    exact key ⟨i, j⟩
  have hτS' : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n (G (C.size i)) hn (D (C.size i)) ε
      (fun l => K ((S i).size l)) H c (mᵢ i) hA (fun l => D ((S i).size l)) (hS i)
      (nestedRankRep C S K H c ε D α i) (ωS i) (τS i) := by
    intro i
    rw [hnest i]
    exact (isGenuineMetaplecticTensorProduct_iff_of_comparison (S i) n (G (C.size i)) hn
      (D (C.size i)) ε _ H c (mS i) (mᵢ i) hA _ (hS i) (φ i) (ωS i) (τS i)).mp (hτS i)
  have hτB' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (C.flatten S) n (G r) hn
    (D r) ε _ H c mB m₀ hA _ hB α ω τB).mp hτB
  have hcompat := refinedPowerCentralCompatible_of_flatten C S K H c m hC hn ε D mᵢ m₀ hS hB hm
    hmᵢ hm₀ τS α hr hdiag hskew hrad ωS hτS' hα ω τB hτB'
  -- an irreducible subquotient of the relative induction gives a factorization
  have key : ∀ Y : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C,
      Y.obj.IsIrreducible →
      Y.obj.IsSubquotient ((refinedCoveredInductionFunctor.{u, u} C S (G r) (D r) hn).obj
        τB.obj) →
      ∃ X : ∀ i : Fin C.length,
          KPGenuineSmoothRep.{u, u} (G (C.size i)) (D (C.size i)).topology ε,
        IsFactorization X Y := by
    intro Y hYirr hYsq
    have hYω : ∀ (z : Subgroup.center (G r).Extension) (v : Y.obj),
        Y.obj.representation ⟨z, center_le_leviPreimage C (G r) z.property⟩ v =
          (ω z : ℂ) • v := fun z =>
      (SmoothRep.isSubquotient_iff_representation.mp hYsq).apply_eq_smul
        (refinedCoveredInduction_apply_center K H c hn D C S ω τB.obj hτB.2.1 z)
    have hYadm := leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn C Y.obj hYirr
    obtain ⟨π, ω', hπirr, hYπ⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible C n
      (G r) hn (D r) ε (fun i => K (C.size i)) H c m hA (fun i => D (C.size i)) hC Y hYirr
      hYadm
    have hY : IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε (fun i => K (C.size i)) H c
        m hA (fun i => D (C.size i)) hC π ω Y := ⟨hYπ.1, hYω, hYπ.2.2⟩
    obtain ⟨X, hX, hYX⟩ := exists_blockSubquotients_of_isSubquotient_refinedInduction C S K H c
      hn D ε m hC mᵢ m₀ hS hB hm hmᵢ hm₀ τS α hr hdiag hskew hrad ωS hτS' hα ω τB hτB' hcompat
      π hπirr Y hY hYsq
    exact ⟨X, hX, (isGenuineMetaplecticTensorProduct_iff_of_comparison C n (G r) hn (D r) ε _ H c
      mC m hA _ hC X ω Y).mpr hYX⟩
  refine ⟨fun hsub => ?_, fun hquot => ?_⟩
  · obtain ⟨Y, hYirr, hYsq, hZY⟩ :=
      exists_irreducible_subquotient_refinedCoveredInduction_of_isSubrepresentation K H c hn D ε
        C S ω τB hτB.1 hτB.2.1 Z hZ hsub
    obtain ⟨X, hXY⟩ := key Y hYirr hYsq
    exact ⟨X, Y, hXY, hZY⟩
  · obtain ⟨Y, hYirr, hYsq, hZY⟩ :=
      exists_irreducible_subquotient_refinedCoveredInduction_of_isQuotient K H c hn D ε
        C S ω τB hτB.1 hτB.2.1 Z hZ hquot
    obtain ⟨X, hXY⟩ := key Y hYirr hYsq
    exact ⟨X, Y, hXY, hZY⟩

end Langlands.KazhdanPatterson
