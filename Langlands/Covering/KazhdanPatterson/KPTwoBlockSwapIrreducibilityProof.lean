import Langlands.Covering.KazhdanPatterson.CoverAmbientParabolicComparison
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderStatement
import Langlands.Covering.KazhdanPatterson.CoveredTwoBlockExchange
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KPTwoBlockWeylConjugateProof
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCuspidality
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Filtration.IrreducibleExactComparison

/-! # Irreducibility under exchange of two covered cuspidal blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Aubert.General Shahidi
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem kpInduction_irreducible_iff_of_associated_cuspidal_product
    (hJH : KPLeviCuspidalJordanHolderStatement.{u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (I : Finset (Fin (r - 1))) (B : BlockShape r) (hBI : kpRootShape r I = B)
    (hB : 0 < B.length)
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology;
      GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)
    (hπ : ∀ i, letI := (Dᵢ i).topology;
      IsKPQuasicuspidal (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (π i).obj.representation)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ τ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ)
    (g : σ.Extension) (hw : KPWeylAssociate σ I I g)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (T : τ.obj ≃ₗ[ℂ] τ'.obj)
      (_hT : ∀ (x : leviPreimage B σ) (v : τ.obj),
        T (τ.obj.representation ⟨g⁻¹ * x.val * g, (hg x.val).mp x.property⟩ v) =
          τ'.obj.representation x (T v)),
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.IsIrreducible ↔
      ((kpNormalizedInduction σ D hn ε B).obj τ').obj.IsIrreducible := by
  subst B
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro T hT
  have hcus := isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct σ D hn ε I
    hB κ H c m hA Dᵢ π hπ ω τ hτ
  have hfull : g ∈ kpStandardLevi σ Finset.univ := by
    rw [kpStandardLevi_univ σ]
    exact Subgroup.mem_top g
  let conj := (conjugationFunctor g hg).obj τ.obj
  let e : conj.representation.Equiv τ'.obj.representation :=
    Representation.Equiv.mk T (fun x => LinearMap.ext (hT x))
  have hFactors := hJH F r n σ D hn Finset.univ I I (Finset.subset_univ I) (Finset.subset_univ I)
    τ.obj τ'.obj hτ.1 hcus g hfull hw hg ⟨(SmoothRep.mkIso e).symm⟩
  let J := kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)
  have hJ : (J.obj τ.obj).IsIrreducible ↔ (J.obj τ'.obj).IsIrreducible := by
    constructor
    · intro hi
      obtain ⟨f⟩ := RepresentationExactComparison.nonempty_equiv_of_sameFactors _ _ hi hFactors
      exact LengthTwo.isIrreducible_of_equiv f hi
    · intro hi
      obtain ⟨f⟩ := RepresentationExactComparison.nonempty_equiv_of_sameFactors _ _ hi
        (haveSameJordanHolderFactors_symm hFactors)
      exact LengthTwo.isIrreducible_of_equiv f hi
  have hCompare (X : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (kpRootShape r I)) :
      ((kpNormalizedInduction σ D hn ε (kpRootShape r I)).obj X).obj.IsIrreducible ↔
        (J.obj X.obj).IsIrreducible := by
    let f := kpAmbientInductionIso σ D hn ε I X
    let Y := ((kpNormalizedInduction σ D hn ε (kpRootShape r I)).obj X).obj
    have hPull : (SmoothRep.pullback (kpStandardLeviUnivEquiv σ D) Y).IsIrreducible ↔
        Y.IsIrreducible :=
      CuspidalSupport.isIrreducible_comp_mulEquiv_iff Y.representation
        (kpStandardLeviUnivEquiv σ D).toMulEquiv
    exact hPull.symm.trans ⟨SmoothRep.isIrreducible_of_iso f, SmoothRep.isIrreducible_of_iso f.symm⟩
  exact (hCompare τ).trans (hJ.trans (hCompare τ').symm)

private theorem blockWeyl_not_mem_equalLevi {F : Type u} [Field F] {r : ℕ} (h : 0 < r) :
    blockWeyl r r F ∉ (twoBlocks r r h h).leviSubgroup F := by
  let B := twoBlocks r r h h
  rintro ⟨a, ha⟩
  let i : Fin r := ⟨0, h⟩
  have hz := B.leviEmbedding_apply_ne F a (i := 0) (j := 1) i i
    (show (0 : Fin 2) ≠ 1 by decide)
  rw [ha, twoBlocks_index_first h h, twoBlocks_index_second h h] at hz
  have ho : blockWeyl r r F (i.castAdd r) (i.natAdd r) = 1 := by
    simpa using blockWeyl_top_right r r F i i
  exact one_ne_zero (ho.symm.trans hz)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem kpTwoBlockSwapIrreducibility_of_jordanHolder
    (hJH : KPLeviCuspidalJordanHolderStatement.{u}) :
    KPTwoBlockSwapIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r h ρ₁ ρ₂ hirr₁ hirr₂
    hcus₁ hcus₂ B m m' ω τ τ' hτ hτ'
  let σ := G (r + r)
  let DA := D (r + r)
  let : TopologicalSpace σ.Extension := DA.topology
  let I := BlockShape.leviRootSubsetEquiv (r + r) B
  let g := sectionMap σ (blockWeyl r r F)
  let v := g⁻¹
  have hv : projection σ v = (blockWeyl r r F)⁻¹ := map_inv (projection σ) g
  let C := coveredLeviTwoBlockConjugation h σ v hv
  have hg (x : σ.Extension) (hx : x ∈ leviPreimage B σ) :
      g * x * g⁻¹ ∈ leviPreimage B σ := by
    have h := (C.symm ⟨x, hx⟩).property
    change v⁻¹ * x * v ∈ leviPreimage B σ at h
    simpa only [v, inv_inv] using h
  have hiff (x : σ.Extension) : x ∈ leviPreimage B σ ↔
      v⁻¹ * x * v ∈ leviPreimage B σ := by
    constructor
    · intro hx
      simpa only [v, inv_inv] using hg x hx
    · intro hx
      have h := (C ⟨v⁻¹ * x * v, hx⟩).property
      change v * (v⁻¹ * x * v) * v⁻¹ ∈ leviPreimage B σ at h
      simpa [mul_assoc] using h
  have hnot : g ∉ leviPreimage B σ := blockWeyl_not_mem_equalLevi (F := F) h
  have hw : KPWeylAssociate σ I I v := by
    refine ⟨(blockWeylPermutation r r)⁻¹, hv.trans ?_⟩
    exact (map_inv (GeneralLinear.permutation (r + r) F) _).symm
  obtain ⟨X, T, hX, hT⟩ := kpTwoBlockWeylConjugate F n hζ hn hA H hH c hc ψ hψ D ε r h ρ₁ ρ₂
    hirr₁ hirr₂ m ω τ hτ g hg hnot
  have hr : 0 < r + r := by omega
  let fam := twoBlocksFamily (T := fun s => letI := (D s).topology;
    GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₁ ρ₂
  let fam' := twoBlocksFamily (T := fun s => letI := (D s).topology;
    GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₂ ρ₁
  have hcus (i : Fin 2) : letI := (D (B.size i)).topology;
      IsKPQuasicuspidal (G (B.size i)) (D (B.size i)) hn (fam i).obj.representation := by
    fin_cases i
    · exact hcus₁
    · exact hcus₂
  have hIrr (i : Fin 2) : letI := (D (B.size i)).topology; (fam' i).obj.IsIrreducible := by
    fin_cases i
    · exact hirr₂
    · exact hirr₁
  have hSwap := kpInduction_irreducible_iff_of_associated_cuspidal_product hJH σ DA hn ε I B
    (kpRootShape_leviRootSubsetEquiv _ B)
    Nat.zero_lt_two (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) fam hcus ω τ X hτ
    v hw hiff T (by simpa only [v, inv_inv] using hT)
  exact hSwap.trans (kpProduct_irreducibility_independent kpMetaplecticTensorProduct hζ hn hA H
    hH c hc ψ hψ D ε B Nat.zero_lt_two hr m m' fam' hIrr ω ω X τ' hX hτ')

/-- Normalized induction of a metaplectic tensor product of two irreducible quasicuspidal
genuine representations of equal rank is irreducible exactly when normalized induction of a
realization with the two blocks exchanged, for the same central character, is irreducible. -/
theorem kpTwoBlockSwapIrreducibility : KPTwoBlockSwapIrreducibilityStatement.{u} :=
  kpTwoBlockSwapIrreducibility_of_jordanHolder kpLeviCuspidalJordanHolder

end Langlands.KazhdanPatterson
