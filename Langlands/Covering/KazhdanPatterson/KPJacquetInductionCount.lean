import Langlands.Covering.KazhdanPatterson.KPRootDataSupportMatrix
import Langlands.Covering.KazhdanPatterson.KPGeometricGradeCuspidalData
import Langlands.Covering.KazhdanPatterson.KPLeviGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPLeviReductionEndomorphism
import Langlands.Representation.Filtration.MultiplicityAdditivityProof
import Langlands.Representation.Filtration.MultiplicityTransportProof
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Classification.UnlinkedSocleProductIrreducibilityProof
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport

/-! # Multiplicity one in the Jacquet module of an induced metaplectic tensor product

For a metaplectic tensor product `τ` on a covered standard Levi `M̃_I` all of whose support
matrices are diagonal, `τ` occurs exactly once in `r^G_I (i^G_I τ)`: in the filtration of the
geometric lemma the term of the identity is `τ`, and no other term contains `τ`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (blockIndex IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor conjugationEquiv conjugationFunctorInnerIso)

attribute [local instance] trivialCoefficientAction

universe u

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The covered standard Levi determines its set of simple roots. -/
theorem eq_of_forall_mem_kpStandardLevi_iff {J J' : Finset (Fin (r - 1))}
    (h : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ x ∈ kpStandardLevi σ J') : J = J' := by
  have hW : ∀ w : Equiv.Perm (Fin r), w ∈ Geometric.blockWeyl (kpRootShape r J) ↔
      w ∈ Geometric.blockWeyl (kpRootShape r J') := by
    intro w
    obtain ⟨x, hx⟩ := projection_surjective σ (permutation r F w)
    rw [← CuspidalSupport.permutation_mem_levi_iff (R := F),
      ← CuspidalSupport.permutation_mem_levi_iff (R := F), ← hx]
    exact h x
  have h1 := (Geometric.blockWeyl_le_iff_cuts_subset (kpRootShape r J) (kpRootShape r J')).mp
    fun w hw => (hW w).mpr hw
  have h2 := (Geometric.blockWeyl_le_iff_cuts_subset (kpRootShape r J') (kpRootShape r J)).mp
    fun w hw => (hW w).mp hw
  rw [kpRootShape_cuts, kpRootShape_cuts] at h1 h2
  exact Finset.Subset.antisymm (Finset.compl_subset_compl.mp h2) (Finset.compl_subset_compl.mp h1)

/-- The normalized Jacquet module `r^K_J (i^K_I τ)` of the induction of an irreducible
representation `τ` has finite length. -/
theorem kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_isIrreducible
    {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hJK : J ⊆ K) :
    letI := D.topology
    ∀ τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), τ.IsIrreducible →
      ((kpLeviJacquet.{u, u} σ D hn hJK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj τ)).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro τ hτ
  obtain ⟨J₀, hJ₀, ρ, hρ, hcusp, j, hj⟩ := (kpLeviCuspidalTheory F r n σ D hn I).1 τ hτ
  let Ind := kpLeviInduction.{u, u} σ D hn hIK
  let Jac := kpLeviJacquet.{u, u} σ D hn hJK
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 I K hIK)
  have hJac := kpLeviJacquet_mapsShortExactIntertwiners σ D hn hJK
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 J K hJK)
  obtain ⟨est⟩ := (kpLeviParabolicStages F r n σ D hn).2 J₀ I K hJ₀ hIK
  let f := Ind.map j ≫ (est.app ρ).hom
  have hf : Function.Injective (SmoothRep.hom f) :=
    (SmoothRep.hom_hom_injective (est.app ρ)).comp (ExactSmoothTransport.map_injective Ind hInd j hj)
  exact Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (Jac.map f)
    (ExactSmoothTransport.map_injective Jac hJac f hf)
    (kpLeviJacquet_kpLeviInduction_hasFiniteLength σ D hn (hJ₀.trans hIK) hJK ρ hρ hcusp)

/-- The term of the geometric lemma whose root sets are both `I` and whose element lies in
`M̃_I` is the original representation. -/
def kpGeometricIdentityGradeIso {I Iw Jw : Finset (Fin (r - 1))} (hIw : Iw ⊆ I) (hJw : Jw ⊆ I)
    (hIwI : Iw = I) (hJwI : Jw = I) (g : σ.Extension) (hgI : g ∈ kpStandardLevi σ I)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    (kpLeviInduction.{u, u} σ D hn hJw).obj
        ((conjugationFunctor g hg).obj ((kpLeviJacquet.{u, u} σ D hn hIw).obj ρ)) ≅ ρ := by
  let : TopologicalSpace σ.Extension := D.topology
  subst hIwI hJwI
  exact kpLeviInductionSelfIso σ hn D hJw _ ≪≫
    (conjugationFunctor g hg).mapIso (kpLeviJacquetSelfIso σ hn D hIw ρ) ≪≫
    conjugationFunctorInnerIso ⟨g, hgI⟩ ρ

end Cover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 8000000 in
/-- **Multiplicity one from diagonal support matrices.** Let `I` be the root set of a nonempty
block shape and `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` a metaplectic tensor product of irreducible genuine
representations on `M̃_I`. If every support matrix of `π` is diagonal and map data with cochain
`1` exist for all block shapes, then `τ` occurs with Jordan–Hölder multiplicity one in
`r^G_I (i^G_I τ)`. -/
theorem hasJordanHolderMultiplicity_kpLeviJacquet_kpLeviInduction_of_diagonal
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I : Finset (Fin (r - 1))} (hB : 0 < (kpRootShape r I).length)
    (π : ∀ i : Fin (kpRootShape r I).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((kpRootShape r I).size i))
        (D ((kpRootShape r I).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((kpRootShape r I).size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun i => K ((kpRootShape r I).size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) ((kpRootShape r I).leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I))
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun i => K ((kpRootShape r I).size i)) H c m hA
      (fun i => D ((kpRootShape r I).size i)) hB π ω τ)
    (hdiag : ∀ P : Fin (kpRootShape r I).length → Fin (kpRootShape r I).length →
        Multiset (KPWeakClass hn K H c D ε),
      IsKPSupportMatrix hn hA K H c D ε (kpRootShape r I) π P → ∀ i j, i ≠ j → P i j = 0) :
    letI := (D r).topology
    HasJordanHolderMultiplicity
      ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
        ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj τ.obj)).obj
      τ.obj.obj 1 := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  have hτirr : τ.obj.IsIrreducible := hτ.1
  let X := (kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
    ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj τ.obj)
  have hXfin : X.HasFiniteLength :=
    kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_isIrreducible (𝒢 r) (D r) hn
      (Finset.subset_univ I) (Finset.subset_univ I) τ.obj hτirr
  obtain ⟨l, s, e, hs⟩ := kpLeviGeometricLemma F r n (𝒢 r) (D r) hn I I Finset.univ
    (Finset.subset_univ I) (Finset.subset_univ I) τ.obj
  have hcount : ∀ j : Fin l, HasJordanHolderMultiplicity (s.gradedRepresentation j) τ.obj.obj
      (if (e j).val = 1 then 1 else 0) := by
    intro j
    obtain ⟨Iw, Jw, hIw, hJw, g, -, hgP, hIwc, hg, ⟨eg⟩⟩ := hs j
    let Gj := s.smoothGradedObject j
    have hGfin : Gj.HasFiniteLength :=
      Aubert.General.RepresentedParabolic.hasFiniteLength_of_isSubquotient hXfin
      (ObjectRepFiltration.smoothGradedObject_isSubquotient s j)
    split_ifs with hj1
    · -- The term of the identity is `τ`.
      have hgP1 : projection (𝒢 r) g = 1 := by rw [hgP, hj1, map_one]
      have hgmem : ∀ L : Finset (Fin (r - 1)), g ∈ kpStandardLevi (𝒢 r) L := fun L => by
        rw [mem_kpStandardLevi, hgP1]
        exact one_mem _
      have hIwI : Iw = I := eq_of_forall_mem_kpStandardLevi_iff (𝒢 r) fun x =>
        ⟨fun hx => ((hIwc x).mp hx).1, fun hx => (hIwc x).mpr
          ⟨hx, mul_mem (mul_mem (hgmem I) hx) (inv_mem (hgmem I))⟩⟩
      have hJwI : Jw = I := eq_of_forall_mem_kpStandardLevi_iff (𝒢 r) fun x => by
        rw [hg x, hIwI]
        constructor
        · intro h
          have h' := mul_mem (mul_mem (hgmem I) h) (inv_mem (hgmem I))
          simpa [mul_assoc] using h'
        · intro h
          exact mul_mem (mul_mem (inv_mem (hgmem I)) h) (hgmem I)
      let e₁ : Gj ≅ τ.obj := eg ≪≫
        kpGeometricIdentityGradeIso (𝒢 r) (D r) hn hIw hJw hIwI hJwI g (hgmem I) hg τ.obj
      have hGirr : Gj.IsIrreducible := SmoothRep.isIrreducible_of_iso e₁.symm hτirr
      have h1 := Classification.UnlinkedSocleProduct.hasJordanHolderMultiplicity_one hGirr
        (SmoothRep.equivOfIso e₁)
      exact (equivJordanHolderMultiplicityTransport ℂ _ Gj.obj (s.gradedRepresentation j)
        τ.obj.obj τ.obj.obj (Representation.Equiv.refl _) (Representation.Equiv.refl _) 1).mp h1
    · -- No other term contains `τ`.
      let M : SmoothRep.FiniteLengthObject ℂ (kpStandardLevi (𝒢 r) I) := ⟨Gj, hGfin⟩
      have hzero : SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity M τ.obj = 0 := by
        by_contra hne
        have hsq := (SmoothRep.compositionMultiplicity_pos_iff_isSubquotient M τ.obj hτirr).mp
          (Nat.pos_of_ne_zero hne)
        have hsq' := hsq.of_iso_right eg
        obtain ⟨J₀, hJ₀, ρc, hρc, hcusp, hsub₁, hw₀, hsb, hsq₂⟩ :=
          exists_cuspidalData_of_isSubquotient_kpGeometricGrade (𝒢 r) (D r) hn hIw hJw
            (e j).property.1 g hgP hg τ.obj τ.obj hτirr hτirr hsq'
        obtain ⟨P, hP, hPdiag⟩ := exists_isKPSupportMatrix_of_rootData hn K H c D ε hA hmd hB π
          hπ m ω τ hτ (hJ₀.trans hIw) ((conjugateRoots_subset hsb).trans hJw) ρc hρc hcusp hsub₁
          (e j).property.1.1 g hgP (mem_kpStandardLevi_conjugateRoots_iff (𝒢 r) hw₀ hsb hgP) hsq₂
        exact hj1 (eq_one_of_isMinimalRepresentative_of_mem_blockWeyl (e j).property.1
          (hPdiag (hdiag P hP)))
      have hw := SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity_witness M τ.obj
      rw [hzero] at hw
      exact (equivJordanHolderMultiplicityTransport ℂ _ Gj.obj (s.gradedRepresentation j)
        τ.obj.obj τ.obj.obj (Representation.Equiv.refl _) (Representation.Equiv.refl _) 0).mp hw
  choose lengths t ht hct using hcount
  obtain ⟨T, hT, hTc⟩ := jordanHolderFiltrationAdditivity ℂ (kpStandardLevi (𝒢 r) I) X.obj
    τ.obj.obj l s lengths (fun j => if (e j).val = 1 then 1 else 0) fun j => ⟨t j, ht j, hct j⟩
  refine ⟨_, T, hT, hTc.trans ?_⟩
  have h1 : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r I) 1 ∧
      (1 : Equiv.Perm (Fin r)) ∈ Geometric.blockWeyl (kpRootShape r Finset.univ) :=
    ⟨⟨fun i => Geometric.index_strictMono _ i, fun i => Geometric.index_strictMono _ i⟩,
      one_mem _⟩
  let one : KPLeviMinimalReps I I Finset.univ := ⟨1, h1⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_eq_one]
  refine ⟨e.symm one, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [Equiv.eq_symm_apply]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Family

end Langlands.KazhdanPatterson
