import Langlands.Covering.KazhdanPatterson.KPTensorUniformJacquetCount
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity
import Langlands.Representation.Classification.MultiplicityOneConstituentProof
import Langlands.Representation.Derivative.ShortExactFunctorLaws

/-! # Jacquet length bounds from induction embeddings -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Representation (IntertwiningMap)

attribute [local instance] trivialCoefficientAction

universe uG uH uV u

section Smooth

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  {P X Y : SmoothRep.{0, uG, uV} ℂ G}

private theorem prod_surjective_of_scalar_actions
    (f : P.representation.IntertwiningMap X.representation)
    (g : P.representation.IntertwiningMap Y.representation)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (z : G) {a b : ℂ} (hab : a ≠ b)
    (hx : ∀ x : X, X.representation z x = a • x) (hy : ∀ y : Y, Y.representation z y = b • y) :
    Function.Surjective (f.prod g) := by
  rintro ⟨x, y⟩
  obtain ⟨p, hp⟩ := hf x
  obtain ⟨q, hq⟩ := hg y
  let u := (a - b)⁻¹ • (P.representation z p - b • p)
  let v := (b - a)⁻¹ • (P.representation z q - a • q)
  have hfp (w : P) : f (P.representation z w) = a • f w :=
    (IntertwiningMap.isIntertwining _ _ f z w).trans (hx _)
  have hgp (w : P) : g (P.representation z w) = b • g w :=
    (IntertwiningMap.isIntertwining _ _ g z w).trans (hy _)
  have hfu : f u = x := by
    change f ((a - b)⁻¹ • (P.representation z p - b • p)) = x
    rw [map_smul, map_sub, hfp, map_smul, hp, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hab)]
  have hgu : g u = 0 := by
    change g ((a - b)⁻¹ • (P.representation z p - b • p)) = 0
    rw [map_smul, map_sub, hgp, map_smul, sub_self, smul_zero]
  have hfv : f v = 0 := by
    change f ((b - a)⁻¹ • (P.representation z q - a • q)) = 0
    rw [map_smul, map_sub, hfp, map_smul, sub_self, smul_zero]
  have hgv : g v = y := by
    change g ((b - a)⁻¹ • (P.representation z q - a • q)) = y
    rw [map_smul, map_sub, hgp, map_smul, hq, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hab.symm)]
  refine ⟨u + v, Prod.ext ?_ ?_⟩
  · change f (u + v) = x
    rw [map_add, hfu, hfv, add_zero]
  · change g (u + v) = y
    rw [map_add, hgu, hgv, zero_add]

private theorem repLength_obj_le_of_surjective
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    (q : P ⟶ X) (hq : Function.Surjective (SmoothRep.hom q)) :
    repLength (J.obj X).representation ≤ repLength (J.obj P).representation :=
  Module.length_le_of_surjective (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom (J.map q)))
    (Derivative.LevelCalculus.map_surjective_of_exact hJ q hq)

private theorem repLength_image_prod
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J) (X Y : SmoothRep.{0, uG, uV} ℂ G) :
    repLength (J.obj (Classification.smoothProduct X Y)).representation =
      repLength (J.obj X).representation + repLength (J.obj Y).representation := by
  let B := Classification.smoothProduct X Y
  let i : X ⟶ B := SmoothRep.ofHom (IntertwiningMap.inl ℂ X.representation Y.representation)
  let p : B ⟶ Y := SmoothRep.ofHom (IntertwiningMap.snd ℂ X.representation Y.representation)
  have hi : Function.Injective (SmoothRep.hom i) := fun _ _ he => congrArg Prod.fst he
  have hp : Function.Surjective (SmoothRep.hom p) :=
    IntertwiningMap.snd_surjective X.representation Y.representation
  have hip : LinearMap.range (SmoothRep.hom i).toLinearMap = LinearMap.ker (SmoothRep.hom p).toLinearMap :=
    congrArg Subrepresentation.toSubmodule (IntertwiningMap.range_inl (A := ℂ)
      (ρ := X.representation) (σ := Y.representation))
  obtain ⟨hJi, hJip, hJp⟩ := hJ X B Y i p hi hp hip
  exact repLength_eq_add_of_exact _ _ hJi hJp hJip

end Smooth

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Relative normalized Jacquet restriction to a refining covered block shape is exact. -/
theorem refinedCoveredFineJacquet_isExact (B : BlockShape r) (S : BlockRefinement B) :
    letI := D.topology
    Derivative.Mirabolic.MapsShortExactIntertwiners (refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : LocallyCompactSpace (leviPreimage B σ) := coveredLeviLocallyCompactSpace B σ D
  have hR : Derivative.Mirabolic.MapsShortExactIntertwiners
      (refinedCoveredJacquetFunctor.{u, u} B S σ D hn) :=
    Aubert.General.jacquetFunctor_mapsShortExactIntertwiners
      (refinedCoveredDecomposition B S σ D hn)
      ((kpParabolicTriple σ D hn (B.flatten S)).closed_U.preimage continuous_subtype_val)
      (refinedCoveredParabolicGeometry B S σ D hn).2
  exact Derivative.LevelCalculus.mapsShortExact_comp hR fun _ _ _ _ _ hi hp hex => ⟨hi, hex, hp⟩

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Composition length of the normalized Jacquet module on an actual covered block shape. -/
def kpJacquetLength (C : BlockShape r) (P : KPGenuineSmoothRep.{u, u} σ D.topology ε) : ℕ∞ :=
  letI := D.topology
  repLength ((kpNormalizedJacquet σ D hn ε C).obj P).obj.representation

set_option maxHeartbeats 1300000 in
/-- For a refinement, the length of the normalized Jacquet module on the fine shape equals
that obtained by restriction to the coarse shape and then to the refinement. -/
theorem kpJacquetLength_eq_repLength_refined (B : BlockShape r) (S : BlockRefinement B)
    (X : KPGenuineSmoothRep.{u, u} σ D.topology ε) :
    kpJacquetLength σ D hn ε (B.flatten S) X =
      (letI := D.topology; repLength ((refinedCoveredFineJacquetFunctor B S σ D hn).obj
        ((kpNormalizedJacquet σ D hn ε B).obj X).obj).representation) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv r (B.flatten S)
  let J := BlockShape.leviRootSubsetEquiv r B
  have hI : kpRootShape r I = B.flatten S := kpRootShape_leviRootSubsetEquiv _ _
  have hJ : kpRootShape r J = B := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ J := leviRootSubsetEquiv_flatten_subset B S
  let τ := ((kpNormalizedJacquet σ D hn ε B).obj X).obj
  let R := kpLeviJacquet σ D hn hIJ
  let V := SmoothRep.pullback (kpWholeLeviEquiv σ D) X.obj
  let eB := kpNormalizedJacquetShapeIso σ D hn ε J hJ X
  let eC := kpNormalizedJacquetShapeIso σ D hn ε I hI X
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).1 I J Finset.univ hIJ (Finset.subset_univ J)
  let E := refinedCoveredFineJacquetKPLeviIso σ D hn B S hIJ hI hJ τ ≪≫
    R.mapIso eB ≪≫ st.app V ≪≫ eC.symm
  let e := kpShapeLeviEquiv σ D I hI
  have h₁ := repLength_comp_surjective ((kpNormalizedJacquet σ D hn ε (B.flatten S)).obj X).obj.representation
    e.toMonoidHom e.surjective
  have h₂ := repLength_comp_surjective ((refinedCoveredFineJacquetFunctor B S σ D hn).obj τ).representation
    e.toMonoidHom e.surjective
  exact h₁.symm.trans ((repLength_congr (SmoothRep.equivOfIso E.symm)).trans h₂)

/-- An irreducible inducing tensor of a representation containing `X` gives a lower bound
on the fine Jacquet length of `X` by its relative Jacquet length. -/
theorem kpJacquetLength_ge_of_induction_embedding (B : BlockShape r) (S : BlockRefinement B)
    (X : KPGenuineSmoothRep.{u, u} σ D.topology ε) (hX : letI := D.topology; X.obj.IsIrreducible)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hsub : letI := D.topology; X.obj.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ).obj) :
    letI := D.topology
    repLength ((refinedCoveredFineJacquetFunctor B S σ D hn).obj τ.obj).representation ≤
      kpJacquetLength σ D hn ε (B.flatten S) X := by
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨j, hj⟩ := hsub
  obtain ⟨q, hq⟩ := kpNormalizedJacquet_hasInducingQuotient σ D hn B ε X τ hX hτ (SmoothRep.hom j) hj
  exact (repLength_obj_le_of_surjective _ (refinedCoveredFineJacquet_isExact σ D hn B S) q hq).trans_eq
    (kpJacquetLength_eq_repLength_refined σ D hn ε B S X).symm

set_option maxHeartbeats 1300000 in
/-- If `X` embeds into the inductions of two irreducible Levi representations whose actions
at one Levi element are distinct scalars, the sum of their relative Jacquet lengths bounds
the fine Jacquet length of `X` below. -/
theorem kpJacquetLength_ge_of_two_induction_embeddings (B : BlockShape r) (S : BlockRefinement B)
    (X : KPGenuineSmoothRep.{u, u} σ D.topology ε) (hX : letI := D.topology; X.obj.IsIrreducible)
    (τ₁ τ₂ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ₁ : letI := D.topology; τ₁.obj.IsIrreducible) (hτ₂ : letI := D.topology; τ₂.obj.IsIrreducible)
    (hsub₁ : letI := D.topology; X.obj.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ₁).obj)
    (hsub₂ : letI := D.topology; X.obj.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ₂).obj)
    (z : leviPreimage B σ) {a b : ℂ} (hab : a ≠ b)
    (ha : letI := D.topology; ∀ x : τ₁.obj, τ₁.obj.representation z x = a • x)
    (hb : letI := D.topology; ∀ y : τ₂.obj, τ₂.obj.representation z y = b • y) :
    letI := D.topology
    repLength ((refinedCoveredFineJacquetFunctor B S σ D hn).obj τ₁.obj).representation +
      repLength ((refinedCoveredFineJacquetFunctor B S σ D hn).obj τ₂.obj).representation ≤
      kpJacquetLength σ D hn ε (B.flatten S) X := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let R := refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn
  have hR := refinedCoveredFineJacquet_isExact σ D hn B S
  obtain ⟨j₁, hj₁⟩ := hsub₁
  obtain ⟨j₂, hj₂⟩ := hsub₂
  obtain ⟨q₁, hq₁⟩ := kpNormalizedJacquet_hasInducingQuotient σ D hn B ε X τ₁ hX hτ₁ (SmoothRep.hom j₁) hj₁
  obtain ⟨q₂, hq₂⟩ := kpNormalizedJacquet_hasInducingQuotient σ D hn B ε X τ₂ hX hτ₂ (SmoothRep.hom j₂) hj₂
  let q : ((kpNormalizedJacquet σ D hn ε B).obj X).obj ⟶ Classification.smoothProduct τ₁.obj τ₂.obj :=
    SmoothRep.ofHom ((SmoothRep.hom q₁).prod (SmoothRep.hom q₂))
  have hq : Function.Surjective (SmoothRep.hom q) :=
    prod_surjective_of_scalar_actions (SmoothRep.hom q₁) (SmoothRep.hom q₂) hq₁ hq₂ z hab ha hb
  exact (repLength_image_prod R hR τ₁.obj τ₂.obj).symm.trans_le
    ((repLength_obj_le_of_surjective R hR q hq).trans_eq
      (kpJacquetLength_eq_repLength_refined σ D hn ε B S X).symm)

end Langlands.KazhdanPatterson
